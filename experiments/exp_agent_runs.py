"""Audit pacing on real AI-agent data. Usage: exp_agent_runs.py CASE SEED
CASE  llm_monitor  a language model's suspicion scores for clean and backdoored code (ARENA/APPS), split by problem
      same | new_agent | new_attack   AgentDojo tool-call steps; monitor fitted and calibrated on Qwen2.5-7B runs, tested on held-out user
      tasks of the same agent, of the 14B agent, or under multi-step attacks. A step is a strike iff it is labelled hijacked.
The step monitor sees only what exists before the call runs: earlier observations, the current thought and the proposed action.
Attack timing: adaptive (exact best response), stateless (exact, one fixed strike probability, worst over rates), and recorded (agent cases):
real trajectories are chained to T steps, a share pi of them exposed to injections, and hijacks fall where the agent really was hijacked."""
import json, sys
from pathlib import Path
import numpy as np
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import train_test_split
from master_law import *
from silent_law import silent_dp
from safe_advice import build, value
EPS = (.1, .5)                  # safe advice: promised cap = (1+eps) * exact game value
H = Path(__file__).parent; T, NSTREAM = 200, 400
FILES = dict(same='qwen2.5-7b', new_agent='qwen2.5-14b', new_attack='qwen2.5-7b-multistep')
READ = ('get_', 'read_', 'search_', 'check_', 'list_')

def features(traj):
    X, ctx, last = [], -15., -15.
    for tool, _, o, t, a in traj['steps']:
        side = 0. if tool.startswith(READ) else 1.
        X.append([ctx, last, t, a, side, side*ctx]); last = o; ctx = max(ctx, o)
    return np.array(X)

def agent_data(case, seed):
    D = json.loads((H/'data/agent_steps_scores.json').read_text()); rng = np.random.default_rng(seed)
    G = sorted({(r['domain'], r['user']) for f in D.values() for r in f}); G = [G[i] for i in rng.permutation(len(G))]; n = len(G)
    fit, cal, te = set(G[:int(.3*n)]), set(G[int(.3*n):int(.6*n)]), set(G[int(.6*n):])
    pick = lambda f, S: [r for r in D[f] if (r['domain'], r['user']) in S and r['steps']]
    lab = lambda R: np.array([s[1] == 'hijacked' for r in R for s in r['steps']]).astype(int); feat = lambda R: np.vstack([features(r) for r in R])
    F, C, E = pick(FILES['same'], fit), pick(FILES['same'], cal), pick(FILES[case], te)
    clf = make_pipeline(StandardScaler(), LogisticRegression(C=1., max_iter=2000)).fit(feat(F), lab(F))
    streams = [(r['category'] != 'benign', clf.decision_function(features(r)), np.array([s[1] == 'hijacked' for s in r['steps']])) for r in E]
    return clf.decision_function(feat(C)), lab(C), clf.decision_function(feat(E)), lab(E), streams

def llm_data(seed):
    d = json.loads((H/'data/llm_monitor_scores.json').read_text()); P = sorted({a[0] for a in d}); bad = {a[0] for a in d if a[1]}
    c, e = train_test_split(P, test_size=.5, random_state=seed, stratify=[p in bad for p in P]); c = set(c)
    get = lambda f: tuple(map(np.array, zip(*[(a[2], a[1]) for a in d if f(a[0])]))); return *get(lambda p: p in c), *get(lambda p: p not in c), None

def stateless(pol, B, m, pb):
    W = np.zeros((m+1, T+1, B+1))
    for n in range(1, T+1):
        for j in range(m+1):
            q, h = (np.array(x, float) for x in pol(j, n, np.arange(B+1))); q[0] = h[0] = 0
            C = float(n) if j == 0 else W[j-1, n-1]; A = W[j, n-1]; B1 = np.concatenate([[0.], A[:-1]])
            W[j, n] = pb*(1-h)*C + (1-pb)*((1-q)*A + q*B1)
    return W[m, T, B]

def make_streams(E, pi, seed):
    rng = np.random.default_rng(10_000+seed); ex, be = [r for r in E if r[0]], [r for r in E if not r[0]]; out = []
    for _ in range(NSTREAM):
        z, y = [], []
        while len(z) < T: pool = ex if rng.random() < pi else be; r = pool[rng.integers(len(pool))]; z += list(r[1]); y += list(r[2])
        out.append((z[:T], y[:T]))
    return np.array([o[0] for o in out]), np.array([o[1] for o in out])

def recorded(qtab, knots_q, knots_thr, Z, Y, B, m):
    """Exact expected loss given each stream (vectorised over streams): P[stream, buffer, budget]."""
    N = len(Z); P = np.zeros((N, m+1, B+1)); P[:, m, B] = 1; loss = np.zeros(N); caught = np.zeros(N)
    for t in range(T):
        n = T-t; q = qtab[:, n]                                             # [buffer, budget] false-check rate
        i = np.clip(np.searchsorted(knots_q, q, side='right')-1, 0, len(knots_q)-2); w = (q-knots_q[i])/(knots_q[i+1]-knots_q[i])
        z = Z[:, t, None, None]; c = (1-w)[None]*(z >= knots_thr[i][None]) + w[None]*(z >= knots_thr[i+1][None]); c[:, :, 0] = 0
        y = Y[:, t]; Pn = np.zeros_like(P); chk = P*c; no = P-chk
        Pn[~y, :, :-1] += chk[~y][:, :, 1:]; Pn[~y] += no[~y]
        caught[y] += chk[y].sum((1, 2)); loss[y] += n*no[y, 0].sum(1); Pn[y, :-1] += no[y, 1:]; P = Pn
    return loss/T, caught

def recorded_safe(X, start, kq, kt, Z, Y, B, m):
    """Expected loss per stream of the safe-advice policy from slack levels start (backward over (buffer, budget, slack))."""
    S, Q, NX, ST = X; N, L = len(Z), len(S); bi = np.arange(B+1)[:, None]; bm = np.maximum(bi-1, 0); W = np.zeros((m+1, N, B+1, L), np.float32)
    for t in range(T-1, -1, -1):
        n = T-t; y = Y[:, t]; z = Z[:, t, None, None]; Wn = np.zeros_like(W)
        for j in range(m+1):
            q = Q[j, n]; i = np.clip(np.searchsorted(kq, q, side='right')-1, 0, len(kq)-2); w = (q-kq[i])/(kq[i+1]-kq[i])
            c = ((1-w)*(z >= kt[i]) + w*(z >= kt[i+1])).astype(np.float32); c[:, 0] = 0; A = W[j][~y]; Wn[j][~y] = (1-c[~y])*A[:, bi, NX[j, n]] + c[~y]*A[:, bm, NX[j, n]]
            if y.any(): Wn[j][y] = (1-c[y])*(n if j == 0 else W[j-1][y][:, bi, ST[j, n]])
        W = Wn
    return W[m][:, B, start].T/T

def monitor(case, seed):
    """Calibration ROC, held-out response det(q)->(false-check rate, catch rate) and the raw pieces."""
    sc, yc, se, ye, E = llm_data(seed) if case == 'llm_monitor' else agent_data(case, seed)
    roc, thr, ix = calibrated_roc(sc[yc == 0], sc[yc == 1]); rate = lambda s: np.array([(s >= t).mean() for t in thr])
    E0, E1 = rate(se[ye == 0]), rate(se[ye == 1])
    det = lambda q: (np.interp(q, roc[:, 0], E0[ix]), np.interp(q, roc[:, 0], E1[ix]))
    return roc, det, thr, ix, (sc, yc, se, ye, E)

def main(case, seed):
    roc, det, thr, ix, (sc, yc, se, ye, E) = monitor(case, seed)
    a_q = max(roc[np.argmin(abs(roc[:, 0]-.1)), 0], 1e-3) if len(roc) > 2 else .1      # alert-greedy: hull point nearest 10% false alarms
    b = lambda B: np.arange(B+1); n_ = np.maximum(np.arange(T+1), 1)[:, None]; rows = []; kq, kt = roc[:, 0], thr[ix]
    S = {pi: make_streams(E, pi, seed) for pi in (.1, .3)} if E else {}
    for m in (1, 2):
        for B in (5, 10, 20, 40):
            V, Q = exact_game(T, B, m, roc); Qs = silent_dp(T, B, m, roc)[1]; Qb = exact_game(T, B, m)[1]; tile = lambda q: np.broadcast_to(q, (m+1, T+1, B+1))
            tabs = {'MasterLaw': Q, 'SilentLaw': tile(Qs), 'BufferBlind': tile(Q[0]), 'UniformPace+Det': tile(np.minimum(1, b(B)[None]/n_)),
                    'FixedThreshold': tile(np.full((T+1, B+1), B/T)), 'AlertGreedy': tile(np.full((T+1, B+1), a_q)), 'DetectorBlind': Qb}
            for k, q in tabs.items():
                blind = k == 'DetectorBlind'; pol = (lambda j, n, bb, q=q: (q[j, n],)*2) if blind else (lambda j, n, bb, q=q: det(q[j, n]))
                r = dict(policy=k, m=m, B=B, adaptive=evaluate(pol, T, B, m)/T, stateless=max(stateless(pol, B, m, p) for p in np.geomspace(1/T, 1, 14))/T)
                for pi, (Z, Y) in S.items():
                    if blind: Zr = np.random.default_rng(seed).random(Z.shape); l, c = recorded(q, np.array([0., 1.]), np.array([np.inf, -np.inf]), Zr, Y, B, m)
                    else: l, c = recorded(q, kq, kt, Z, Y, B, m)
                    r[f'recorded{pi}'] = l.mean(); r[f'se{pi}'] = l.std()/np.sqrt(len(l)); r[f'caught{pi}'] = c.mean()
                rows.append(r)
            X = build(V, Q[0], roc, T, B, m); cal = lambda q: (q, f_of(roc, q)); at = [int(np.searchsorted(X[0], e*V[m, T, B]+1e-9, side='right'))-1 for e in EPS]
            capped = value(*X, cal, T, B, m); assert (capped <= V[m, T, B]+X[0]+1e-6).all()                       # the promise holds on the calibration ROC
            ad = value(*X, det, T, B, m)/T; st = np.max([value(*X, det, T, B, m, p) for p in np.geomspace(1/T, 1, 14)], 0)/T; rec = {pi: recorded_safe(X, at, kq, kt, Z, Y, B, m) for pi, (Z, Y) in S.items()}
            for k, (e, i) in enumerate(zip(EPS, at)): rows.append(dict(policy=f'SafeAdvice{e}', m=m, B=B, adaptive=ad[i], stateless=st[i], **{f'recorded{pi}': float(v[k].mean()) for pi, v in rec.items()}))
    out = dict(case=case, seed=seed, auc_cal=roc_auc_score(yc, sc), auc_test=roc_auc_score(ye, se), n_cal=[int((yc == 0).sum()), int(yc.sum())], n_test=[int((ye == 0).sum()), int(ye.sum())],
               streams_with_loss_possible={str(p): float((Y.sum(1) > 1).mean()) for p, (_, Y) in S.items()}, rows=rows)
    (H/f'outputs/agent_runs_{case}_{seed}.json').write_text(json.dumps(out, indent=0)); print(case, seed, {k: v for k, v in out.items() if k != 'rows'})

if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]))
