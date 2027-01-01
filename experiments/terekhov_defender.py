"""Terekhov et al. (2026, "Control Tax", arXiv:2506.05296, ICLR 2026) as a DEFENDER in the agent settings of the paper.

Their sequential not-anytime model (Sec. 3.2, App. H.4, App. J): the blue team fixes in advance a non-increasing allocation
p_1 >= ... >= p_N with sum_i p_i = cN (expected audit fraction per round, budget held on average); at round i it audits the
solutions whose monitor score passes the threshold s(p_i, p_b), with t(s) p_b + f(s)(1-p_b) = p_i, which tends to f(s) = p_i
(FPR = p_i) as p_b -> 0 (their t~(x)=t(s(x,0))). The red team is stateless: it attempts at each round with probability p_b, an
attempt succeeds with probability p_+, and the red team wins with the first unaudited success. The blue team solves
    min_p max_{p_b} P_w(p, N; p_b),
    P_w = sum_k [1 - t(s(p_k,p_b))] p_b p_+ prod_{i<k} [1 - t(s(p_i,p_b)) p_b - (1 - t(s(p_i,p_b))) p_b p_+],
numerically (Adam over a sigmoid parameterisation, p_b on a log grid of 500 points in [1e-7, 1], restarts from p(tau)=k e^{-beta tau}).

Mapping to the pacing game (T steps, hard budget B, buffer m, loss = remaining horizon n at the (m+1)-th unchecked strike):
  N = T, c = B/T, p_+ = 1 (every unchecked strike succeeds), FPR q_i = p_i (their p_b -> 0 threshold), the schedule is
  open loop: at step i = T-n+1 the defender checks calm steps with rate q_i and strikes with rate f(q_i) as long as b >= 1
  (the hard budget truncates it; at b = 0 nothing is checked, as for every policy in the pipeline). It ignores b and the buffer.
Two versions, both computed from the CALIBRATION ROC only, as the law is:
  'Terekhov':     their own minimax problem (their objective P_w, p_+ = 1, their p_b grid), solved exactly enough (dual gap
                  reported) by multiplicative weights over p_b with an exact water-filling best response of the defender.
                  With p_+ = 1, P_w = sum_k (1 - f(q_k)) p_b (1-p_b)^{k-1}, which is convex in q, so this is a convex problem.
  'Terekhov-exp': their initialisation family p(tau) = min(1, k e^{-beta tau}), sum_i p(i/N) = cN, with the one free
                  parameter k in [c, 1] chosen to minimise the worst stateless loss IN OUR GAME (loss n, buffer m, hard
                  budget) on the calibration ROC, worst over the same 14 strike rates the pipeline uses. k = c is FixedThreshold.
Evaluation reuses exp_agent_runs (monitor, stateless, recorded, make_streams) and master_law.evaluate unchanged.
scikit-learn is not installed here, so if it is missing a numpy shim of the five sklearn calls exp_agent_runs makes is
installed first (StandardScaler, LogisticRegression(C=1) solved by Newton's method, roc_auc_score, a re-implementation of
train_test_split's stratified shuffle split). `validate` checks the shim against the committed agent_runs_*.json.
Usage: terekhov_defender.py validate | run CASE SEED | summarize
"""
import json, sys, types
from pathlib import Path
import numpy as np

H = Path(__file__).parent; O = H/'outputs'
sys.path.insert(0, str(H))


# ---------------------------------------------------------------- numpy shim of the sklearn calls used by exp_agent_runs
def _install_sklearn_shim():
    class StandardScaler:
        def fit(self, X, y=None):
            X = np.asarray(X, float); self.mean_ = X.mean(0); s = X.std(0); s[s == 0] = 1.; self.scale_ = s; return self
        def transform(self, X): return (np.asarray(X, float) - self.mean_)/self.scale_

    class LogisticRegression:
        """L2 logistic regression, objective 0.5||w||^2 + C sum log(1+exp(-y(xw+b))), intercept unpenalised (sklearn's
        lbfgs objective), solved to machine precision by damped Newton (sklearn stops at tol=1e-4)."""
        def __init__(self, C=1., max_iter=100, **kw): self.C = C
        def fit(self, X, y):
            X = np.asarray(X, float); y = np.asarray(y); s = np.where(y == y.max(), 1., -1.); n, p = X.shape
            Z = np.c_[X, np.ones(n)]; w = np.zeros(p+1); R = np.eye(p+1); R[-1, -1] = 0
            def obj(w): return .5*w[:p]@w[:p] + self.C*np.logaddexp(0, -s*(Z@w)).sum()
            for _ in range(200):
                z = Z@w; sg = 1/(1+np.exp(s*z)); g = R@w - self.C*Z.T@(s*sg)
                Hh = R + self.C*(Z*(sg*(1-sg))[:, None]).T@Z; dw = np.linalg.solve(Hh, g); t = 1.; f0 = obj(w)
                while obj(w-t*dw) > f0 - 1e-4*t*g@dw and t > 1e-10: t /= 2
                w = w - t*dw
                if np.abs(g).max() < 1e-12: break
            self.coef_, self.intercept_ = w[:p][None], np.array([w[p]]); return self
        def decision_function(self, X): return np.asarray(X, float)@self.coef_[0] + self.intercept_[0]

    class Pipeline:
        def __init__(self, *steps): self.steps = steps
        def fit(self, X, y):
            for st in self.steps[:-1]: X = st.fit(X, y).transform(X)
            self.steps[-1].fit(X, y); return self
        def decision_function(self, X):
            for st in self.steps[:-1]: X = st.transform(X)
            return self.steps[-1].decision_function(X)

    def roc_auc_score(y, s):
        y = np.asarray(y).astype(bool); s = np.asarray(s, float); u, inv = np.unique(s, return_inverse=True)
        r = np.empty(len(u)); c = np.bincount(inv); cs = np.cumsum(c); r = cs - (c-1)/2.          # average ranks, ties shared
        rk = r[inv]; n1, n0 = y.sum(), (~y).sum(); return float((rk[y].sum() - n1*(n1+1)/2)/(n1*n0))

    def _approximate_mode(class_counts, n_draws, rng):
        continuous = class_counts/class_counts.sum()*n_draws; floored = np.floor(continuous); need = int(n_draws - floored.sum())
        if need > 0:
            rem = continuous - floored
            for v in np.sort(np.unique(rem))[::-1]:
                (inds,) = np.where(rem == v); add = min(len(inds), need); inds = rng.choice(inds, size=add, replace=False)
                floored[inds] += 1; need -= add
                if need == 0: break
        return floored.astype(int)

    def train_test_split(*arrays, test_size=None, random_state=None, stratify=None, **kw):
        """sklearn's StratifiedShuffleSplit(n_splits=1) path of train_test_split (float test_size, int random_state)."""
        assert stratify is not None and isinstance(test_size, float)
        n = len(arrays[0]); n_test = int(np.ceil(test_size*n)); n_train = n - n_test
        classes, y_ind = np.unique(np.asarray(stratify), return_inverse=True); cc = np.bincount(y_ind)
        cls_idx = np.split(np.argsort(y_ind, kind='mergesort'), np.cumsum(cc)[:-1]); rng = np.random.RandomState(random_state)
        n_i = _approximate_mode(cc, n_train, rng); t_i = _approximate_mode(cc - n_i, n_test, rng); tr, te = [], []
        for i in range(len(classes)):
            perm = cls_idx[i].take(rng.permutation(cc[i]), mode='clip'); tr.extend(perm[:n_i[i]]); te.extend(perm[n_i[i]:n_i[i]+t_i[i]])
        tr, te = rng.permutation(tr), rng.permutation(te); out = []
        for a in arrays:
            if isinstance(a, list): out += [[a[i] for i in tr], [a[i] for i in te]]
            else: a = np.asarray(a); out += [a[tr], a[te]]
        return out

    mods = {k: types.ModuleType(k) for k in ('sklearn', 'sklearn.linear_model', 'sklearn.pipeline', 'sklearn.preprocessing', 'sklearn.metrics', 'sklearn.model_selection')}
    mods['sklearn.linear_model'].LogisticRegression = LogisticRegression; mods['sklearn.pipeline'].make_pipeline = Pipeline
    mods['sklearn.preprocessing'].StandardScaler = StandardScaler; mods['sklearn.metrics'].roc_auc_score = roc_auc_score
    mods['sklearn.model_selection'].train_test_split = train_test_split; sys.modules.update(mods)


try:
    import sklearn  # noqa: F401
    SHIM = False
except ImportError:
    _install_sklearn_shim(); SHIM = True
import exp_agent_runs as ear                     # noqa: E402  (monitor, stateless, recorded, make_streams, T)
from master_law import exact_game, evaluate, f_of  # noqa: E402

T = ear.T; RATES = np.geomspace(1/T, 1, 14)       # the pipeline's stateless strike rates
PB_GRID = np.geomspace(1e-7, 1, 500)              # Terekhov et al. App. J inner grid


# ---------------------------------------------------------------- Terekhov et al.'s minimax allocation (their objective)
def _waterfill(W, roc, budget):
    """max sum_k W_k f(q_k) s.t. sum q_k = budget, 0<=q_k<=1, f concave piecewise linear. Returns q (non-increasing if W is)."""
    dq = np.diff(roc[:, 0]); sl = np.diff(roc[:, 1])/np.where(dq > 0, dq, 1); keep = dq > 0; dq, sl = dq[keep], sl[keep]
    K = len(W); gain = W[:, None]*sl[None]; order = np.lexsort((np.tile(np.arange(len(dq)), K), np.repeat(np.arange(K), len(dq)), -gain.ravel()))
    wid = np.tile(dq, K)[order]; cum = np.cumsum(wid); take = np.clip(budget - (cum - wid), 0, wid); q = np.zeros(K)
    np.add.at(q, np.repeat(np.arange(K), len(dq))[order], take); return np.minimum(q, 1.)


def terekhov_pw(q, roc, pb=PB_GRID):
    """Their P_w(p,N;p_b) with p_+ = 1 and FPR q_k = p_k: sum_k (1-f(q_k)) p_b (1-p_b)^{k-1}, for every p_b."""
    k = np.arange(len(q)); Wk = pb[:, None]*np.exp(k[None]*np.log1p(-np.minimum(pb, 1-1e-16))[:, None]); Wk[pb >= 1, 0] = 1; Wk[pb >= 1, 1:] = 0
    return Wk@(1 - f_of(roc, q)), Wk


def terekhov_minimax(roc, N, budget, iters=4000):
    """min_q max_{p_b in grid} P_w by multiplicative weights over p_b (attacker) and exact best responses (defender).
    Returns the averaged defender schedule, its exact max over the grid (primal) and the best dual lower bound."""
    _, Wk = terekhov_pw(np.zeros(N), roc); M = len(PB_GRID); mu = np.full(M, 1/M); qsum = np.zeros(N); lo = 0.; eta = .5
    for it in range(1, iters+1):
        W = mu@Wk; q = _waterfill(W, roc, budget); lo = max(lo, float(W@(1 - f_of(roc, q))))   # value of best response = dual bound
        qsum += q; loss = Wk@(1 - f_of(roc, q)); mu = mu*np.exp(eta*loss/max(loss.max(), 1e-12)); mu /= mu.sum()
    qbar = qsum/iters; qbar = np.sort(qbar)[::-1]                                 # Lemma 1: non-increasing (already is)
    return qbar, float(terekhov_pw(qbar, roc)[0].max()), lo


# ---------------------------------------------------------------- their exponential family, tuned for OUR loss (stateless)
def exp_schedule(k, N, budget):
    """p(tau) = min(1, k e^{-beta tau}) at tau = i/N, i=1..N, with sum = budget (beta by bisection); k=c gives beta=0."""
    c = budget/N
    if k <= c + 1e-12: return np.full(N, c)
    tau = np.arange(1, N+1)/N; lo, hi = 0., 1e3
    for _ in range(200):
        b = (lo+hi)/2; s = np.minimum(1, k*np.exp(-b*tau)).sum(); lo, hi = (b, hi) if s > budget else (lo, b)
    return np.minimum(1, k*np.exp(-(lo+hi)/2*tau))


def sched_table(q, m, B):
    """Open-loop schedule -> pipeline table Q[j, n, b]: step i = T-n+1 uses q_i whenever b >= 1."""
    Q = np.zeros((m+1, T+1, B+1)); Q[:, 1:, :] = q[::-1][None, :, None]; Q[:, :, 0] = 0; return Q


def sched_policy(Q, det): return lambda j, n, b: det(Q[j, n][b] if np.ndim(b) else Q[j, n, b])


def worst_stateless(pol, B, m, rates=RATES): return max(ear.stateless(pol, B, m, p) for p in rates)/T


KGRID = lambda c: np.unique(np.r_[c, c + (1-c)*np.linspace(0, 1, 26)[1:]])


def tune_exp(roc, B, m):
    cal = lambda q: (q, f_of(roc, q)); best = None
    for k in KGRID(B/T):
        q = exp_schedule(k, T, B); v = worst_stateless(sched_policy(sched_table(q, m, B), cal), B, m)
        if best is None or v < best[1] - 1e-12: best = (float(k), v, q)
    return best


# ---------------------------------------------------------------- experiment
def run(case, seed):
    roc, det, thr, ix, (sc, yc, se, ye, E) = ear.monitor(case, seed); kq, kt = roc[:, 0], thr[ix]; rows = []; meta = {}
    S = {pi: ear.make_streams(E, pi, seed) for pi in (.1, .3)} if E else {}
    for B in (5, 10, 20, 40):
        qT, prim, dual = terekhov_minimax(roc, T, B); meta[f'B{B}'] = dict(terekhov_primal=prim, terekhov_dual=dual, terekhov_q_first=float(qT[0]), terekhov_q_last=float(qT[-1]), terekhov_sum=float(qT.sum()))
        for m in (1, 2):
            V, Q = exact_game(T, B, m, roc); k, vcal, qE = tune_exp(roc, B, m); meta[f'B{B}'][f'm{m}_exp_k'] = k; meta[f'B{B}'][f'm{m}_exp_cal_stateless'] = vcal
            tabs = {'MasterLaw': Q, 'BufferBlind': np.broadcast_to(Q[0], Q.shape), 'Terekhov': sched_table(qT, m, B), 'Terekhov-exp': sched_table(qE, m, B)}
            for name, q in tabs.items():
                pol = lambda j, n, b, q=q: det(q[j, n][b] if np.ndim(b) else q[j, n, b])
                r = dict(policy=name, m=m, B=B, adaptive=evaluate(pol, T, B, m)/T, stateless=worst_stateless(pol, B, m))
                for pi, (Z, Y) in S.items():
                    l, c = ear.recorded(np.ascontiguousarray(q), kq, kt, Z, Y, B, m); r[f'recorded{pi}'] = float(l.mean()); r[f'caught{pi}'] = float(c.mean())
                rows.append(r)
    out = dict(case=case, seed=seed, sklearn_shim=SHIM, auc_cal=ear.roc_auc_score(yc, sc), auc_test=ear.roc_auc_score(ye, se),
               n_cal=[int((yc == 0).sum()), int(yc.sum())], n_test=[int((ye == 0).sum()), int(ye.sum())], tuning=meta, rows=rows)
    (O/f'terekhov_{case}_{seed}.json').write_text(json.dumps(out, indent=0)); return out


def validate(cases=('llm_monitor', 'same', 'new_agent', 'new_attack'), seeds=range(5)):
    """Rebuild the monitor with the shim and recompute archived results for existing defenders."""
    rep = []
    for case in cases:
        for seed in seeds:
            ref = json.loads((O/f'agent_runs_{case}_{seed}.json').read_text()); roc, det, thr, ix, (sc, yc, se, ye, E) = ear.monitor(case, seed)
            d = dict(case=case, seed=seed, auc_cal=[ref['auc_cal'], ear.roc_auc_score(yc, sc)], auc_test=[ref['auc_test'], ear.roc_auc_score(ye, se)],
                     n_cal=[ref['n_cal'], [int((yc == 0).sum()), int(yc.sum())]], n_test=[ref['n_test'], [int((ye == 0).sum()), int(ye.sum())]], cells=[])
            kq, kt = roc[:, 0], thr[ix]; S = {pi: ear.make_streams(E, pi, seed) for pi in (.1,)} if E else {}
            for m, B in ((1, 5), (2, 20)):
                V, Q = exact_game(T, B, m, roc); b = np.arange(B+1); n_ = np.maximum(np.arange(T+1), 1)[:, None]
                tabs = {'MasterLaw': Q, 'BufferBlind': np.broadcast_to(Q[0], Q.shape), 'UniformPace+Det': np.broadcast_to(np.minimum(1, b[None]/n_), Q.shape)}
                for k, q in tabs.items():
                    pol = lambda j, n, bb, q=q: det(q[j, n][bb] if np.ndim(bb) else q[j, n, bb]); rr = [r for r in ref['rows'] if r['policy'] == k and r['m'] == m and r['B'] == B][0]
                    mine = dict(adaptive=evaluate(pol, T, B, m)/T, stateless=worst_stateless(pol, B, m))
                    for pi, (Z, Y) in S.items(): mine[f'recorded{pi}'] = float(ear.recorded(np.ascontiguousarray(q), kq, kt, Z, Y, B, m)[0].mean())
                    d['cells'].append(dict(policy=k, m=m, B=B, **{met: [rr[met], v] for met, v in mine.items()}))
            dev = max(abs(v[0]-v[1]) for c in d['cells'] for met, v in c.items() if met not in ('policy', 'm', 'B'))
            d['max_abs_dev'] = dev; rep.append(d); print(case, seed, 'auc', d['auc_cal'], d['auc_test'], 'n', d['n_test'], 'max |dev| over cells', dev, flush=True)
    (O/'terekhov_validation.json').write_text(json.dumps(dict(sklearn_shim=SHIM, runs=rep), indent=0))


CASES = ('llm_monitor', 'same', 'new_agent', 'new_attack'); POLS = ('MasterLaw', 'BufferBlind', 'Terekhov', 'Terekhov-exp')


def summarize():
    out = {}
    for c in CASES:
        R = [json.loads(p.read_text()) for p in sorted(O.glob(f'terekhov_{c}_[0-9].json'))]
        if not R: continue
        rows = [dict(r, seed=x['seed']) for x in R for r in x['rows']]; o = out[c] = dict(n_seeds=len(R), seeds=[x['seed'] for x in R], metrics={})
        for met in ('adaptive', 'stateless', 'recorded0.1', 'recorded0.3'):
            if met not in rows[0]: continue
            cell = {}
            for r in rows: cell.setdefault((r['m'], r['B'], r['seed']), {})[r['policy']] = r[met]
            keys = sorted(cell); mean = {p: 100*float(np.mean([cell[k][p] for k in keys])) for p in POLS}
            cmp = lambda a, b: [sum(cell[k][a] < cell[k][b]-1e-9 for k in keys), sum(cell[k][a] > cell[k][b]+1e-9 for k in keys), len(keys), float(np.mean([cell[k][a] for k in keys])/np.mean([cell[k][b] for k in keys]))]
            seed_means = {p: [100*float(np.mean([cell[k][p] for k in keys if k[2] == s])) for s in o['seeds']] for p in POLS}
            o['metrics'][met] = dict(mean_pct=mean, sd_over_seeds_pct={p: float(np.std(v, ddof=1)) if len(v) > 1 else None for p, v in seed_means.items()},
                                     law_vs={p: cmp('MasterLaw', p) for p in POLS[1:]}, terekhov_vs={p: cmp('Terekhov', p) for p in ('BufferBlind', 'Terekhov-exp')})
    (O/'terekhov_summary.json').write_text(json.dumps(out, indent=1))
    LAB = dict(MasterLaw=r'Pacing policy (ours)$^\dagger$', BufferBlind='Buffer-blind policy', Terekhov=r'Terekhov et al.\ minimax', **{'Terekhov-exp': r'Terekhov et al., exp.\ family$^\ast$'})
    cols = [('llm_monitor', 'adaptive'), ('llm_monitor', 'stateless'), ('same', 'adaptive'), ('same', 'stateless'), ('same', 'recorded0.1'),
            ('new_agent', 'adaptive'), ('new_agent', 'stateless'), ('new_agent', 'recorded0.1'), ('new_attack', 'adaptive'), ('new_attack', 'stateless'), ('new_attack', 'recorded0.1')]
    lines = []
    for p in POLS:
        vals = []
        for c, met in cols:
            v = out[c]['metrics'][met]['mean_pct']; x = v[p]; vals.append((r'\textbf{%.1f}' if x <= min(v.values())+5e-3 else '%.1f') % x)
        lines.append(' & '.join([LAB[p]] + vals) + r' \\')
    tex = (r'\begin{table*}[t]\centering\footnotesize\setlength{\tabcolsep}{4.2pt}' '\n'
           r'\caption{The allocation of \citet{terekhov2026controltax} as a defender in the settings of Table~\ref{tab:agent-sd}. Loss in \% of the horizon at $T=200$. Lower is better. Means over $m\in\{1,2\}$, $B\in\{5,10,20,40\}$ and five splits. Columns and the first two rows are as in Table~\ref{tab:agent-sd}. Both Terekhov rows are fixed schedules from the calibration ROC with false-check rate $q_i=p_i$ at step $i$ while budget remains. \emph{Minimax}: their own problem $\min_p\max_{p_b}P_w$ with $\sum_ip_i=B$. $^\ast$Their exponential family $p(\tau)=\min\{1,ke^{-\beta\tau}\}$. We choose $k$ on the calibration ROC to minimise the worst stateless loss in our game. $^\dagger$Needs tolerated failures to be noticed. Best in bold.}\label{tab:terekhov}' '\n'
           r'\begin{tabular}{lccccccccccc}\toprule' '\n'
           r'& \multicolumn{2}{c}{LLM code monitor} & \multicolumn{3}{c}{Tool agent, same} & \multicolumn{3}{c}{Tool agent, new model} & \multicolumn{3}{c}{Tool agent, new attack}\\\cmidrule(lr){2-3}\cmidrule(lr){4-6}\cmidrule(lr){7-9}\cmidrule(lr){10-12}' '\n'
           r'Defender & Adapt. & Stat. & Adapt. & Stat. & Rec. & Adapt. & Stat. & Rec. & Adapt. & Stat. & Rec.\\\midrule' '\n'
           + '\n'.join(lines) + '\n' r'\bottomrule\end{tabular}\end{table*}' '\n')
    (H.parent/'results/table_terekhov.tex').write_text(tex)
    for c, o in out.items():
        print('\n##', c)
        for met, v in o['metrics'].items(): print(met, {p: round(x, 2) for p, x in v['mean_pct'].items()}, 'law_vs', {p: (*x[:3], round(x[3], 3)) for p, x in v['law_vs'].items()}, 'T_vs', {p: (*x[:3], round(x[3], 3)) for p, x in v['terekhov_vs'].items()})


if __name__ == '__main__':
    if sys.argv[1] == 'validate': validate()
    elif sys.argv[1] == 'run': print({k: v for k, v in run(sys.argv[2], int(sys.argv[3])).items() if k != 'rows'})
    elif sys.argv[1] == 'summarize': summarize()
