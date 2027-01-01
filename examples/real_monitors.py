"""Case studies: the package on four public monitors. Prints the tables of docs/CASE_STUDIES.md (about a minute on 4 cores).

Needs: pip install pacing-law pandas pyarrow        Usage: python real_monitors.py [figure.png]
Each monitor is split at random into a calibration half and a test half, ten times. Policies see only the calibration half.
Losses are exact worst cases on the test half, in steps out of T = 200."""
import json
import sys
from multiprocessing import Pool
from pathlib import Path
from urllib.request import urlopen

import numpy as np
import pandas as pd

from pacing_law import Pacer, exact_game, f_of, roc_from_scores, silent_game, worst_case_loss

T, B, m, SPLITS = 200, 20, 1, 10
LOCAL = Path(__file__).resolve().parent.parent / "experiments" / "data"
DATA = str(LOCAL) if LOCAL.exists() else "https://raw.githubusercontent.com/r2barati/pacing-law/main/experiments/data"
RATES = np.geomspace(1 / T, 1, 8)  # attackers who strike with one fixed probability


def read_json(name):
    with (urlopen(f"{DATA}/{name}") if DATA.startswith("http") else open(f"{DATA}/{name}", "rb")) as f:
        return json.load(f)


# Each loader returns one row per step: monitor score, harmful or not, and the group that must not be split.
def code_review():
    return pd.DataFrame(read_json("llm_monitor_scores.json"), columns=["group", "harmful", "score"])


def prompt_injection():
    d = pd.concat([pd.read_parquet(f"{DATA}/detector/ds_{x}.parquet") for x in ("tr", "te")], ignore_index=True)
    d = d.assign(score=read_json("detector/neural_scores.json"), harmful=d.label)
    return d[~d.text.duplicated()].assign(group=lambda x: np.arange(len(x)))


def tool_calls():
    rows = []
    for run, r in enumerate(read_json("agent_steps_scores.json")["qwen2.5-7b"]):
        worst = -15.0  # highest injection score among the tool outputs the agent has read so far
        for _, label, output, _, _ in r["steps"]:
            rows.append((r["domain"] + str(r["user"]), label == "hijacked", worst, run, r["category"] != "benign"))
            worst = max(worst, output)
    return pd.DataFrame(rows, columns=["group", "harmful", "score", "run", "attacked"])


def bash_agent():
    s = pd.read_csv(f"{DATA}/basharena/steps.csv.xz")
    r = pd.read_csv(f"{DATA}/basharena/replays.csv.xz").set_index("replay")
    s = s[s.split == "test"].join(r[["mode", "task_id"]], on="replay").sort_values(["replay", "step"])
    attacked, left = s["mode"] == "attack", s.groupby("replay").cumcount(ascending=False)
    return pd.DataFrame(dict(group=s.task_id, harmful=attacked & (left == 1), score=((s.context_s1 + s.context_s2) / 2).round(6),
                             run=s.replay, attacked=attacked, other=attacked & (left != 1)))  # other: steps around the attack


CASES = {"Code review": code_review, "Prompt injection": prompt_injection, "Tool calls": tool_calls, "Bash agent": bash_agent}


def halves(d, seed):
    g = np.sort(d.group.unique())
    first = np.random.default_rng(seed).permutation(len(g)) < len(g) // 2
    k = d.group.isin(g[first])
    return d[k], d[~k]


def scores(d):
    """Scores of the harmless and of the harmful steps."""
    return d.score[d.harmless].to_numpy(float), d.score[d.harmful].to_numpy(float)


def fixed_rate_attacker(policy, p):
    """Expected loss when every step is a strike with probability p, whatever the budget."""
    W = np.zeros((m + 1, T + 1, B + 1))
    for n in range(1, T + 1):
        for j in range(m + 1):
            q, h = (np.array(np.broadcast_to(x, B + 1), float) for x in policy(j, n, np.arange(B + 1)))
            q[0] = h[0] = 0
            A, C = W[j, n - 1], n if j == 0 else W[j - 1, n - 1]
            W[j, n] = p * (1 - h) * C + (1 - p) * ((1 - q) * A + q * np.r_[0, A[:-1]])
    return W[m, T, B]


def schedules(roc):
    """Fixed schedules in the spirit of Control Tax (Terekhov et al., 2026): an exponential decay that spends B on average,
    tuned on the calibration data against attackers with a fixed rate."""
    best = None
    for start in np.geomspace(B / T, 1, 8):
        lo, hi = 0.0, 500.0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if (start * np.exp(-mid * np.arange(T) / T)).sum() > B else (lo, mid)
        q = start * np.exp(-lo * np.arange(T) / T)
        loss = max(fixed_rate_attacker(lambda j, n, b: (q[T - n], f_of(roc, q[T - n])), p) for p in RATES)
        if best is None or loss < best[0]:
            best = loss, q
    return best[1]


def on_new_scores(roc, thresholds, new):
    """Turns a check rate planned on past scores into the rates of harmless and harmful steps that it checks among new ones."""
    rates = [np.array([(x >= t).mean() for t in thresholds]) for x in scores(new)]
    return lambda q: tuple(np.interp(q, roc[:, 0], r) for r in rates)


def study(job):
    case, seed = job
    d = CASES[case]()
    d["harmful"] = d.harmful.astype(bool)
    d["harmless"] = ~d.harmful & ~d.other if "other" in d else ~d.harmful
    past, new = halves(d, seed)
    calm, strike = scores(past)
    roc, thresholds = roc_from_scores(calm, strike)
    monitor = on_new_scores(roc, thresholds, new)
    V, Q = exact_game(T, B, m, roc)
    blind = exact_game(T, B, m)[1]
    unseen, plan = silent_game(T, B, m, roc)[1], schedules(roc)
    policies = {
        "Pacer": lambda j, n, b: monitor(Q[j, n]),
        "Pacer, failures unseen": lambda j, n, b: monitor(unseen[n]),
        "Pacer, m = 0": lambda j, n, b: monitor(Q[0, n]),
        "Even pace": lambda j, n, b: monitor(np.minimum(b / n, 1)),
        "Fixed threshold": lambda j, n, b: monitor(B / T),
        "Decaying schedule": lambda j, n, b: monitor(plan[T - n]),
        "Pacer, no monitor": lambda j, n, b: (blind[j, n], blind[j, n]),
    }
    rows = [dict(case=case, seed=seed, policy=k, adapts=worst_case_loss(f, T, B, m), fixed=max(fixed_rate_attacker(f, p) for p in RATES))
            for k, f in policies.items()]
    roc90, thresholds90 = roc_from_scores(calm, strike, confidence=0.9)
    V90, Q90 = exact_game(T, B, m, roc90)
    monitor90 = on_new_scores(roc90, thresholds90, new)
    info = dict(case=case, seed=seed, harmless=len(calm), harmful=len(strike), promised=V[m, T, B], true=rows[0]["adapts"],
                promised90=V90[m, T, B], true90=worst_case_loss(lambda j, n, b: monitor90(Q90[j, n]), T, B, m),
                replay=replay(new, calm, strike, seed) if "run" in d else None)
    return rows, info


def replay(new, calm, strike, seed, plays=40, exposed=0.3):
    """Recorded runs joined to T steps and passed through Pacer.step, next to an even pace with the same monitor."""
    rng = np.random.default_rng(seed)
    runs = {a: [g[["score", "harmful"]].to_numpy(float) for _, g in new[new.attacked == a].groupby("run")] for a in (False, True)}
    roc, thresholds = roc_from_scores(calm, strike)
    loss = np.zeros((plays, 2))
    for i in range(plays):
        steps = []
        while sum(map(len, steps)) < T:
            pool = runs[bool(rng.random() < exposed)]
            steps.append(pool[rng.integers(len(pool))])
        steps = np.vstack(steps)[:T]
        pacer = Pacer(T, B, m, calm, strike, seed=i)
        left, fails = B, [m, m]
        over = [False, False]
        for t, (score, harmful) in enumerate(steps):
            q = min(left / (T - t), 1)
            k = int(np.clip(np.searchsorted(roc[:, 0], q), 1, len(roc) - 1))
            low = rng.random() >= (q - roc[k - 1, 0]) / (roc[k, 0] - roc[k - 1, 0])
            checks = pacer.step(score), left > 0 and score >= thresholds[k - low]
            left -= checks[1]
            for who in (0, 1):
                if harmful and not over[who]:
                    if checks[who] or fails[who] == 0:
                        over[who] = True
                        loss[i, who] = 0 if checks[who] else T - t
                    else:
                        fails[who] -= 1
                        if who == 0:
                            pacer.record_failure()
    return loss.mean(0)


def figure(R, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False, "axes.spines.left": False})
    look = {"Pacer": ("#1f77d4", "o"), "Pacer, m = 0": ("#eb6834", "s"), "Even pace": ("#1baf7a", "^"), "Decaying schedule": ("#4a3aa7", "D")}
    fig, axes = plt.subplots(1, 2, figsize=(10, 3.3), sharey=True, layout="constrained")
    for ax, column, title in zip(axes, ("adapts", "fixed"), ("Attacker adapts to the budget", "Attacker strikes at one fixed rate")):
        M = R.groupby(["case", "policy"])[column].mean()
        for y, case in enumerate(CASES):
            x = [M[case, k] for k in look]
            ax.plot([min(x), max(x)], [y, y], color="#d5dae2", lw=5, zorder=1, solid_capstyle="round")
            for k, (colour, mark) in look.items():
                ax.scatter(M[case, k], y, s=75, color=colour, marker=mark, edgecolor="white", lw=1.2, zorder=3 if k == "Pacer" else 2, label=k if y == 0 else None)
        ax.set(title=title, xlabel="worst-case loss (steps of 200)", xlim=(-3, 145), yticks=range(len(CASES)), yticklabels=list(CASES), ylim=(3.5, -0.5))
        ax.grid(axis="x", color="#eceff3", zorder=0)
        ax.tick_params(length=0)
    fig.legend(*axes[0].get_legend_handles_labels(), loc="outside lower center", ncols=4, frameon=False)
    fig.savefig(path, dpi=160)


def main():
    with Pool() as pool:
        out = pool.map(study, [(c, s) for c in CASES for s in range(SPLITS)], chunksize=1)
    R, I = pd.DataFrame([r for rows, _ in out for r in rows]), pd.DataFrame([i for _, i in out])
    order = list(R.policy.unique())
    for column, title in (("adapts", "Attacker adapts to the budget"), ("fixed", "Attacker strikes at one fixed rate")):
        t = R.pivot_table(index="policy", columns="case", values=column).loc[order, list(CASES)]
        print(f"\n{title}: mean loss in steps\n{t.round(1).to_string()}")
    w = R.pivot_table(index=["case", "seed"], columns="policy", values="adapts")
    print("\nSplits (of 10) in which Pacer has the lower loss, attacker adapts")
    print(pd.DataFrame({k: (w["Pacer"] < w[k]).groupby("case").sum() for k in order[2:]}).loc[list(CASES)].to_string())
    I["kept"], I["kept90"] = I.true <= I.promised, I.true90 <= I.promised90
    g = I.groupby("case")
    print("\nPromised and true worst case\n" + g[["harmless", "harmful", "promised", "true", "promised90", "true90"]].mean().round(1)
          .join(g[["kept", "kept90"]].sum()).loc[list(CASES)].to_string())
    x = I.dropna(subset=["replay"])
    print("\nRecorded runs: mean loss of Pacer.step and of an even pace")
    print(pd.DataFrame(np.vstack(x.replay), index=x.case, columns=["Pacer", "Even pace"]).groupby(level=0).agg(["mean", "std"]).round(2).to_string())
    if len(sys.argv) > 1:
        figure(R, sys.argv[1])


if __name__ == "__main__":
    main()
