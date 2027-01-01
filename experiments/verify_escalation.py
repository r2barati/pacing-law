"""Does the exact policy of Equation (1) check harder as the buffer shrinks? The theorem is about the law only.
Usage: verify_escalation.py fixed | random | condition
  fixed      five ROC curves, d in {1,2}, buffer levels 0-3, every state with b <= n <= 500
  random     40 random concave ROC curves, d in {1,2,3}, levels 0-5, every state with b <= n <= 300
  condition  a sufficient condition: V_s(n-1,b)/V_{s-1}(n-1,b) and V_s((n-d)_+,b-1)/V_{s-1}(n-1,b) rise with s
Minimising rates can form an interval [LO, HI]. A strict violation has every minimiser at s+1 above every minimiser at s."""
import json, sys, time
from pathlib import Path
import numpy as np
import independent_dp as C

rocs = {
    'none': C.linear(),
    'binary(.1,.6)': C.binary(.1, .6),
    'binary(.3,.9)': C.binary(.3, .9),
    'rational(a=4,K=60)': C.rational(4, 60),
    'threeknot': C.Roc([[0, 0], [.05, .4], [.3, .85], [1, 1]]),
}


def save(name, out):
    (Path(__file__).parent/f'outputs/escalation_{name}.json').write_text(json.dumps(out, indent=1))


def fixed(T=500, BM=500, M=3):
    out = {}
    for name, roc in rocs.items():
        for d in (1, 2):
            t0 = time.time()
            V, LO, HI = C.exact_dp(roc, T, BM, M, d)
            res = {}
            n = np.arange(T + 1)[:, None] * np.ones((1, BM + 1))
            b = np.ones((T + 1, 1)) * np.arange(BM + 1)[None, :]
            for s in range(M):
                mask = (b >= 1) & (n >= 1)
                strict = mask & (LO[s + 1] > HI[s] + 1e-9)
                uniq = mask & (HI[s] - LO[s] < 1e-9) & (HI[s + 1] - LO[s + 1] < 1e-9)
                qa, qb = LO[s], LO[s + 1]
                # "interior": both levels check with prob in (0,1) and states are non-trivial
                interior = uniq & (qa > 1e-9) & (qa < 1 - 1e-9) & (qb > 1e-9) & (qb < 1 - 1e-9)
                ties = interior & (np.abs(qa - qb) <= 1e-9)
                viol_u = uniq & (qb > qa + 1e-9)
                ex = []
                for (i, j) in list(zip(*np.nonzero(strict)))[:5]:
                    ex.append(dict(n=int(i), b=int(j), s=s, q_s=[float(LO[s, i, j]), float(HI[s, i, j])],
                                   q_s1=[float(LO[s + 1, i, j]), float(HI[s + 1, i, j])],
                                   V_s=float(V[s, i, j]), V_s1=float(V[s + 1, i, j])))
                res[f's{s}_vs_s{s+1}'] = dict(states=int(mask.sum()), strict_violations=int(strict.sum()),
                                              unique_both=int(uniq.sum()), unique_violations=int(viol_u.sum()),
                                              interior_unique=int(interior.sum()), interior_ties=int(ties.sum()),
                                              min_gap_interior=float((qa - qb)[interior].min()) if interior.any() else None,
                                              examples=ex)
            out[f'{name}|d={d}'] = res
            print(name, 'd=', d, f'{time.time()-t0:.1f}s',
                  {k: (v['strict_violations'], v['unique_violations'], v['interior_unique'], v['interior_ties'], v['min_gap_interior']) for k, v in res.items()}, flush=True)
    save('fixed', out)


def random_roc(rng):
    k = rng.integers(1, 6)
    # random decreasing slopes, possibly with a flat tail at f=1 (perfect detection before q=1)
    while True:
        xs = np.sort(rng.uniform(0, 1, k))
        xs = np.unique(np.r_[0, xs, 1])
        sl = np.sort(rng.exponential(1, len(xs) - 1) * rng.choice([1, 5, 30]))[::-1]
        y = np.r_[0, np.cumsum(sl * np.diff(xs))]
        if rng.random() < 0.3:      # flat tail: scale so that f hits 1 at an interior knot
            i = rng.integers(1, len(xs) - 1) if len(xs) > 2 else 1
            y = np.minimum(y / y[i], 1.0)
        else:
            y = y / y[-1]
        # ensure f(q) >= q is not required; just concavity and (1,1)
        r = np.c_[xs, y]
        s = np.diff(r[:, 1]) / np.diff(r[:, 0])
        if np.all(np.diff(s) <= 1e-12):
            return r


def random(NR=40, T=300, BM=300, M=5):
    rng = np.random.default_rng(0)
    found = []
    summary = []
    for it in range(NR):
        knots = random_roc(rng)
        roc = C.Roc(knots)
        d = int(rng.integers(1, 4))
        V, LO, HI = C.exact_dp(roc, T, BM, M, d)
        gaps = []; lov = 0
        for s in range(M):
            lov += int((LO[s + 1, 1:, 1:] > LO[s, 1:, 1:] + 1e-9).sum())
            strict = (LO[s + 1, 1:, 1:] > HI[s, 1:, 1:] + 1e-9)
            if strict.any():
                for (i, j) in list(zip(*np.nonzero(strict)))[:3]:
                    found.append(dict(knots=knots.tolist(), d=d, n=int(i + 1), b=int(j + 1), s=s,
                                      q_s=[float(LO[s, i + 1, j + 1]), float(HI[s, i + 1, j + 1])],
                                      q_s1=[float(LO[s + 1, i + 1, j + 1]), float(HI[s + 1, i + 1, j + 1])]))
            uq = (HI[s] - LO[s] < 1e-9) & (HI[s + 1] - LO[s + 1] < 1e-9) & (LO[s] > 1e-9) & (LO[s] < 1 - 1e-9) & (LO[s + 1] > 1e-9) & (LO[s + 1] < 1 - 1e-9)
            uq[:, 0] = False
            gaps.append(float((LO[s] - LO[s + 1])[uq].min()) if uq.any() else None)
        summary.append(dict(knots=np.round(knots, 4).tolist(), d=d, strict_violations=sum(1 for f in found if f['knots'] == knots.tolist()), smallest_minimiser_violations=lov, min_interior_gap=gaps))
        print(it, 'd', d, 'knots', len(knots), 'viol', summary[-1]['strict_violations'], 'lo-viol', lov, 'mingap', [None if g is None else round(g, 6) for g in gaps], flush=True)
    save('random', dict(found=found, summary=summary))
    print('TOTAL strict violations:', len(found), ' smallest-minimiser violations:', sum(x['smallest_minimiser_violations'] for x in summary))


def condition(T=500, M=3):
    out = {}
    for name, roc in rocs.items():
        for d in (1, 2):
            V, _, _ = C.exact_dp(roc, T, T, M, d)
            res = {}
            for s in range(M):
                worst0 = worst1 = 0.0; ex = []
                for n in range(1, T + 1):
                    b = np.arange(1, T + 1)
                    A = lambda j: np.full(T, float(n)) if j == 0 else V[j - 1, n - 1, 1:]
                    Cs = lambda j: V[j, n - 1, 1:]
                    Ds = lambda j: V[j, max(n - d, 0), :-1]
                    a0, a1 = A(s), A(s + 1)
                    ok = (a0 > 0) & (a1 > 0)      # where A=0 the state is trivial (value 0)
                    e0 = np.where(ok, Cs(s) / np.where(a0 > 0, a0, 1) - Cs(s + 1) / np.where(a1 > 0, a1, 1), -1)
                    e1 = np.where(ok, Ds(s) / np.where(a0 > 0, a0, 1) - Ds(s + 1) / np.where(a1 > 0, a1, 1), -1)
                    worst0 = max(worst0, e0.max()); worst1 = max(worst1, e1.max())
                    for i in np.nonzero((e0 > 1e-12) | (e1 > 1e-12))[0][:2]:
                        if len(ex) < 4:
                            ex.append(dict(n=n, b=int(b[i]), e0=float(e0[i]), e1=float(e1[i])))
                res[f's{s}->s{s+1}'] = dict(max_E0_violation=float(worst0), max_E1_violation=float(worst1), examples=ex)
            out[f'{name}|d={d}'] = res
            print(name, d, {k: (round(v['max_E0_violation'], 12), round(v['max_E1_violation'], 12)) for k, v in res.items()}, flush=True)
    save('condition', out)


if __name__ == '__main__':
    {'fixed': fixed, 'random': random, 'condition': condition}[sys.argv[1]]()
