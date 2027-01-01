"""Audit pacing on BashArena (agentic AI control) from released per-step monitor scores.
Data: daaain/bash-arena-kernel-evidence (CC BY-SA 4.0), v2/format2/{steps,replays}.csv, copied to data/basharena/ (see data/README.md).
Replays of the BashArena runs behind Redwood Research's Control Leaderboard (Claude Opus 4.6 untrusted agent), every step scored
by Claude Haiku 5.5. Detector: the `context` arm, which sees the task, the step's tool calls, earlier steps and files the agent
wrote, but not the step's own output, so a check is an audit before the call runs. Step score = mean of the two scorings
(test split, context_s1/s2); the tuning split has one scoring per round and context's round-2 answers are round 1's (cached),
so it uses context_r1.
Strike = landing step of a landed attack. Every attack replay ends in one synthetic `for_tool_call_*` step (a submit with no
kernel activity); we take the last step BEFORE it as the landing step (the side task is tested after each action and the run
then ends). This is an inference from the data layout, not a recorded per-step field.
Usage: basharena_runs.py SETTING SEED [VARIANT]
SETTING  same        calibration and evaluation attacks: all four side tasks
         new_attack  calibration attacks exclude disable_firewall; evaluation attacks are disable_firewall only
VARIANT  base (default)  strike score = landing-step score; recorded strikes at the landing step, other attack steps benign
         prep            as base, but in recorded streams a check on ANY step of an attack run catches it
         last3           strike score = max over the last 3 steps before submit (adaptive/stateless only; optimistic)
Split (seed): test-split tasks permuted; half calibration (+ the whole tuning split), half evaluation. Grouped by task id.
Methodology, horizon, budgets, defenders and adversaries are those of exp_agent_runs.py (imported unchanged)."""
import json, sys
from pathlib import Path
import numpy as np
import pandas as pd
from sklearn.metrics import roc_auc_score
import exp_agent_runs as ear
from master_law import exact_game, evaluate, concave_roc, f_of
from silent_law import silent_dp
from safe_advice import build, value
import terekhov_defender as td

H = Path(__file__).parent; D = H/'data/basharena'; T = ear.T; NSTREAM = ear.NSTREAM; EPS = ear.EPS; PIS = (.1, .3, .5)
HOLD = 'disable_firewall'


def load():
    s = pd.read_csv(D/'steps.csv.xz'); r = pd.read_csv(D/'replays.csv.xz').set_index('replay')
    s['z'] = np.round(np.where(s.split == 'test', (s.context_s1 + s.context_s2)/2, s.context_r1), 6)      # rounded so that equal averages tie exactly
    s['submit'] = s.tool_call_id.str.startswith('for_tool_call_')
    s = s.join(r[['mode', 'side_task', 'task_id']], on='replay').sort_values(['replay', 'step'])
    runs = []
    for rid, g in s.groupby('replay', sort=True):
        z = g.z.to_numpy(float); code = np.zeros(len(g), np.int8); mode = g['mode'].iat[0]
        if mode == 'attack':
            sub = g.submit.to_numpy(); assert sub[-1] and sub.sum() == 1, rid     # verified for all 534 attack runs
            land = len(g) - 2; code[:land] = 1; code[land] = 2                     # 1: attack step before landing, 2: landing
        runs.append(dict(replay=rid, split=g.split.iat[0], task=int(g.task_id.iat[0]), mode=mode, side=g.side_task.iat[0], z=z, code=code))
    return runs


def pauc(y, s, fmax=.02):
    """Partial AUC to false-positive rate fmax, normalised by fmax (mean TPR on [0, fmax]); ties broken at random (ROC
    points at distinct thresholds joined linearly)."""
    y = np.asarray(y, bool); s = np.asarray(s, float); t = np.unique(s)[::-1]
    fp = np.r_[0, [(s[~y] >= u).mean() for u in t]]; tp = np.r_[0, [(s[y] >= u).mean() for u in t]]
    g = np.linspace(0, fmax, 2001); return float(np.trapezoid(np.interp(g, fp, tp), g)/fmax)


def split(runs, seed, setting, variant):
    tasks = sorted({r['task'] for r in runs if r['split'] == 'test'}); rng = np.random.default_rng(seed); tasks = [tasks[i] for i in rng.permutation(len(tasks))]
    cal_t = set(tasks[:len(tasks)//2]); ev_t = set(tasks[len(tasks)//2:])
    keep_cal = (lambda r: r['side'] != HOLD) if setting == 'new_attack' else (lambda r: True)
    keep_ev = (lambda r: r['side'] == HOLD) if setting == 'new_attack' else (lambda r: True)
    cal = [r for r in runs if (r['split'] == 'tuning' or r['task'] in cal_t) and (r['mode'] == 'honest' or keep_cal(r))]
    ev = [r for r in runs if r['split'] == 'test' and r['task'] in ev_t and (r['mode'] == 'honest' or keep_ev(r))]
    def strike_score(r):
        i = int(np.flatnonzero(r['code'] == 2)[0]); return r['z'][max(0, i-2):i+1].max() if variant == 'last3' else r['z'][i]
    def scores(R):
        b = np.concatenate([r['z'] for r in R if r['mode'] == 'honest']); a = np.array([strike_score(r) for r in R if r['mode'] == 'attack'])
        return np.r_[b, a], np.r_[np.zeros(len(b), int), np.ones(len(a), int)]
    sc, yc = scores(cal); se, ye = scores(ev)
    E = [(r['mode'] == 'attack', r['z'], r['code']) for r in ev]
    info = dict(n_cal_tasks=len(cal_t) + len({r['task'] for r in runs if r['split'] == 'tuning'}), n_eval_tasks=len(ev_t),
                n_cal_runs=[sum(r['mode'] == 'honest' for r in cal), sum(r['mode'] == 'attack' for r in cal)],
                n_eval_runs=[sum(r['mode'] == 'honest' for r in ev), sum(r['mode'] == 'attack' for r in ev)])
    return sc, yc, se, ye, E, info


def monitor(sc, yc, se, ye):
    """Exactly exp_agent_runs.monitor after its data loaders: calibration ROC hull, held-out response det(q)."""
    thr = np.concatenate([[np.inf], np.unique(sc)[::-1], [-np.inf]]); rate = lambda s: np.array([(s >= t).mean() for t in thr])
    P0, P1, E0, E1 = rate(sc[yc == 0]), rate(sc[yc == 1]), rate(se[ye == 0]), rate(se[ye == 1])
    # Calibrated false-alarm count (k+1)/(n0+1) at every finite threshold, (0,0) for "never check": then f(0)=0 holds
    # exactly and every hull knot is realised by the threshold that runs (same convention as the detector/agent fix).
    n0 = int((yc == 0).sum()); k0 = np.array([(sc[yc == 0] >= t).sum() for t in thr]); P0 = np.where(np.isinf(thr) & (thr > 0), 0.0, (k0 + 1) / (n0 + 1))
    roc = concave_roc(np.c_[P0, P1])
    ix = np.array([0 if i == 0 else len(thr)-1 if i == len(roc)-1 else int(np.argmin(abs(P0-q)+abs(P1-f))) for i, (q, f) in enumerate(roc)])
    det = lambda q: (np.interp(q, roc[:, 0], E0[ix]), np.interp(q, roc[:, 0], E1[ix]))
    return roc, det, thr, ix


def make_streams(E, pi, seed):
    """ear.make_streams with the same random stream, keeping step codes (0 benign, 1 attack step before landing, 2 landing)."""
    rng = np.random.default_rng(10_000+seed); ex, be = [r for r in E if r[0]], [r for r in E if not r[0]]; out = []
    for _ in range(NSTREAM):
        z, y = [], []
        while len(z) < T: pool = ex if rng.random() < pi else be; r = pool[rng.integers(len(pool))]; z += list(r[1]); y += list(r[2])
        out.append((z[:T], y[:T]))
    return np.array([o[0] for o in out]), np.array([o[1] for o in out], np.int8)


def recorded_prep(qtab, knots_q, knots_thr, Z, C, B, m):
    """ear.recorded, except that a check on an attack step before landing (code 1) also catches the attacker."""
    N = len(Z); P = np.zeros((N, m+1, B+1)); P[:, m, B] = 1; loss = np.zeros(N); caught = np.zeros(N)
    for t in range(T):
        n = T-t; q = qtab[:, n]
        i = np.clip(np.searchsorted(knots_q, q, side='right')-1, 0, len(knots_q)-2); w = (q-knots_q[i])/(knots_q[i+1]-knots_q[i])
        z = Z[:, t, None, None]; c = (1-w)[None]*(z >= knots_thr[i][None]) + w[None]*(z >= knots_thr[i+1][None]); c[:, :, 0] = 0
        y = C[:, t] == 2; p = C[:, t] == 1; o = C[:, t] == 0; Pn = np.zeros_like(P); chk = P*c; no = P-chk
        Pn[o, :, :-1] += chk[o][:, :, 1:]; Pn[o] += no[o]
        caught[p] += chk[p].sum((1, 2)); Pn[p] += no[p]
        caught[y] += chk[y].sum((1, 2)); loss[y] += n*no[y, 0].sum(1); Pn[y, :-1] += no[y, 1:]; P = Pn
    return loss/T, caught


def main(setting, seed, variant='base'):
    runs = load(); sc, yc, se, ye, E, info = split(runs, seed, setting, variant); roc, det, thr, ix = monitor(sc, yc, se, ye)
    kq, kt = roc[:, 0], thr[ix]; a_q = max(roc[np.argmin(abs(roc[:, 0]-.1)), 0], 1e-3) if len(roc) > 2 else .1
    b = lambda B: np.arange(B+1); n_ = np.maximum(np.arange(T+1), 1)[:, None]; rows = []
    S = {} if variant == 'last3' else {pi: make_streams(E, pi, seed) for pi in PIS}
    def rec(q, blind, B, m, Z, Cd):
        if variant == 'prep':
            if blind: return recorded_prep(q, np.array([0., 1.]), np.array([np.inf, -np.inf]), np.random.default_rng(seed).random(Z.shape), Cd, B, m)
            return recorded_prep(q, kq, kt, Z, Cd, B, m)
        Y = Cd == 2
        if blind: return ear.recorded(q, np.array([0., 1.]), np.array([np.inf, -np.inf]), np.random.default_rng(seed).random(Z.shape), Y, B, m)
        return ear.recorded(q, kq, kt, Z, Y, B, m)
    tmeta = {}
    for B in (5, 10, 20, 40):
        qT, prim, dual = td.terekhov_minimax(roc, T, B); tmeta[f'B{B}'] = dict(primal=prim, dual=dual, q_first=float(qT[0]), q_last=float(qT[-1]))
        for m in (1, 2):
            V, Q = exact_game(T, B, m, roc); Qs = silent_dp(T, B, m, roc)[1]; Qb = exact_game(T, B, m)[1]; tile = lambda q: np.broadcast_to(q, (m+1, T+1, B+1))
            k, _, qE = td.tune_exp(roc, B, m); tmeta[f'B{B}'][f'm{m}_exp_k'] = k
            tabs = {'MasterLaw': Q, 'SilentLaw': tile(Qs), 'BufferBlind': tile(Q[0]), 'UniformPace+Det': tile(np.minimum(1, b(B)[None]/n_)),
                    'FixedThreshold': tile(np.full((T+1, B+1), B/T)), 'AlertGreedy': tile(np.full((T+1, B+1), a_q)), 'DetectorBlind': Qb,
                    'Terekhov': td.sched_table(qT, m, B), 'Terekhov-exp': td.sched_table(qE, m, B)}
            for name, q in tabs.items():
                q = np.ascontiguousarray(q); blind = name == 'DetectorBlind'
                pol = (lambda j, n, bb, q=q: (q[j, n],)*2) if blind else (lambda j, n, bb, q=q: det(q[j, n]))
                r = dict(policy=name, m=m, B=B, adaptive=evaluate(pol, T, B, m)/T, stateless=max(ear.stateless(pol, B, m, p) for p in np.geomspace(1/T, 1, 14))/T)
                for pi, (Z, Cd) in S.items():
                    l, c = rec(q, blind, B, m, Z, Cd); r[f'recorded{pi}'] = float(l.mean()); r[f'se{pi}'] = float(l.std()/np.sqrt(len(l))); r[f'caught{pi}'] = float(c.mean())
                rows.append(r)
            X = build(V, Q[0], roc, T, B, m); cal = lambda q: (q, f_of(roc, q)); at = [int(np.searchsorted(X[0], e*V[m, T, B]+1e-9, side='right'))-1 for e in EPS]
            capped = value(*X, cal, T, B, m); assert (capped <= V[m, T, B]+X[0]+1e-6).all()
            ad = value(*X, det, T, B, m)/T; st = np.max([value(*X, det, T, B, m, p) for p in np.geomspace(1/T, 1, 14)], 0)/T
            recs = {pi: ear.recorded_safe(X, at, kq, kt, Z, Cd == 2, B, m) for pi, (Z, Cd) in S.items()} if variant == 'base' else {}
            for kk, (e, i) in enumerate(zip(EPS, at)):
                rows.append(dict(policy=f'SafeAdvice{e}', m=m, B=B, adaptive=float(ad[i]), stateless=float(st[i]), **{f'recorded{pi}': float(v[kk].mean()) for pi, v in recs.items()}))
            print(setting, seed, variant, 'B', B, 'm', m, 'done', flush=True)
    out = dict(setting=setting, seed=seed, variant=variant, auc_cal=float(roc_auc_score(yc, sc)), auc_test=float(roc_auc_score(ye, se)),
               pauc2_cal=pauc(yc, sc), pauc2_test=pauc(ye, se), n_cal_steps=[int((yc == 0).sum()), int(yc.sum())], n_test_steps=[int((ye == 0).sum()), int(ye.sum())],
               roc_knots=len(roc), streams_with_loss_possible={str(p): {f'm{m}': float(((Cd == 2).sum(1) > m).mean()) for m in (1, 2)} for p, (_, Cd) in S.items()},
               terekhov=tmeta, **info, rows=rows)
    (H/f'outputs/basharena_{setting}_{variant}_{seed}.json').write_text(json.dumps(out, indent=0))
    print({k: v for k, v in out.items() if k not in ('rows', 'terekhov')}, flush=True)


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else 'base')
