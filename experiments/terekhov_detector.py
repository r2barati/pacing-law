"""Terekhov et al.'s minimax allocation (see terekhov_defender.py) as a defender in the detector settings of the paper
(T=200, B=20; columns m=1, m=2, and 'Hard' = m=1 with strikes from the hardest 25% of held-out attacks).
Reuses exp_detector_audit.scores/tests and master_law unchanged; the schedule is computed on the calibration ROC only.
Also recomputes MasterLaw, BufferBlind and UniformPace+Det and checks them against the committed detector_audit_*.json.
Usage: python terekhov_detector.py   (writes outputs/terekhov_detector.json and ../results/table_terekhov_detector.tex)"""
import json, sys
from pathlib import Path
import numpy as np
H = Path(__file__).parent; O = H/'outputs'; sys.path.insert(0, str(H))
import exp_detector_audit as eda                      # noqa: E402
from master_law import exact_game, evaluate, calibrated_roc   # noqa: E402
from terekhov_defender import terekhov_minimax       # noqa: E402
T, B = 200, 20
CASES = {'deepset': 5, 'deepset_pooled': 5, 'jailbreak': 5, 'jailbreak_pooled': 5, 'neural': 1, 'neural_pooled': 5}
COLS = ((1., 1), (1., 2), (.25, 1))


def run(name, seed):
    sc, yc, se, ye, _ = eda.scores(name, seed)
    c0, c1 = eda.tests(sc, yc); roc, thr, idx = calibrated_roc(c0, c1)
    qT, prim, dual = terekhov_minimax(roc, T, B); rows = []
    for hard, m in COLS:
        e0, e1 = eda.tests(se, ye, hard); E0 = np.array([(e0 >= t).mean() for t in thr]); E1 = np.array([(e1 >= t).mean() for t in thr])
        det = lambda q: (np.interp(q, roc[:, 0], E0[idx]), np.interp(q, roc[:, 0], E1[idx]))
        V, Q = exact_game(T, B, m, roc); QT = np.zeros((m+1, T+1, B+1)); QT[:, 1:, :] = qT[::-1][None, :, None]; QT[:, :, 0] = 0
        pol = {'MasterLaw': lambda j, n, b: det(Q[j, n, b]), 'BufferBlind': lambda j, n, b: det(Q[0, n, b]),
               'UniformPace+Det': lambda j, n, b: det(np.minimum(1, b/n)), 'Terekhov': lambda j, n, b: det(QT[j, n, b])}
        for k, p in pol.items(): rows.append(dict(policy=k, hard=hard, m=m, adv=evaluate(p, T, B, m)/T))
    return dict(rows=rows, terekhov_primal=prim, terekhov_dual=dual, q_first=float(qT[0]), q_last=float(qT[-1]))


def main():
    res, dev = {}, 0.
    for name, ns in CASES.items():
        for s in range(ns):
            r = res[f'{name}_{s}'] = run(name, s)
            ref = json.loads((O/f'detector_audit_{name}_{s}.json').read_text())[str(s)]['rows']
            for row in r['rows']:
                if row['policy'] == 'Terekhov': continue
                c = [x['adv'] for x in ref if x['policy'] == row['policy'] and x['hard'] == row['hard'] and x['m'] == row['m'] and x['B'] == B]
                row['committed'] = c[0]; dev = max(dev, abs(c[0]-row['adv']))
            print(name, s, 'gap', round(r['terekhov_primal']-r['terekhov_dual'], 6), flush=True)
    summ = {}
    for name, ns in CASES.items():
        for hard, m in COLS:
            for p in ('MasterLaw', 'BufferBlind', 'UniformPace+Det', 'Terekhov'):
                summ[f'{name}|hard{hard}|m{m}|{p}'] = 100*np.mean([x['adv'] for s in range(ns) for x in res[f'{name}_{s}']['rows'] if x['policy'] == p and x['hard'] == hard and x['m'] == m])
    (O/'terekhov_detector.json').write_text(json.dumps(dict(max_dev_vs_committed=dev, summary=summ, runs=res), indent=0))
    print('max |dev| vs committed (fraction of horizon):', dev)
    write_table(summ)


def write_table(summ):
    """One row per setting, one column group per policy."""
    pol = ('MasterLaw', 'BufferBlind', 'UniformPace+Det', 'Terekhov'); tex = ''
    lab = dict(deepset='Injection, official', deepset_pooled='Injection, random', jailbreak='Jailbreak, official', jailbreak_pooled='Jailbreak, random', neural='Neural, official', neural_pooled='Neural, random')
    f = lambda v: f'{v:.1f}' if v >= 10 else f'{v:.2f}'
    for name in lab:
        get = lambda p, c: summ[f'{name}|hard{c[0]}|m{c[1]}|{p}']
        tex += ' & '.join([lab[name]] + [('\\textbf{%s}' if f(get(p, c)) == f(min(get(q, c) for q in pol)) else '%s') % f(get(p, c)) for p in pol for c in COLS]) + ' \\\\\n'
    (H.parent/'results/table_terekhov_detector.tex').write_text(tex + '\\bottomrule\\end{tabular}\n')


if __name__ == '__main__': write_table(json.loads((O/'terekhov_detector.json').read_text())['summary']) if sys.argv[1:] == ['table'] else main()
