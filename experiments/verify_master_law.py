"""Verify the master law against exact finite games: V>=U, gap rate, escalation, convexity,
closed forms, and the oblivious/adaptive separation. Usage: verify_master_law.py CASE"""
import json, sys, math
from pathlib import Path
import numpy as np
from scipy.optimize import brentq, linprog
from master_law import *
CASES = {'perfect_d1': (PERFECT, 1), 'perfect_d4': (PERFECT, 4),
         'roc_d1': (np.array([[0, 0], [.1, .8], [1, 1.]]), 1), 'roc3_d3': (np.array([[0, 0], [.05, .5], [.3, .9], [1, 1.]]), 3)}
def closed(r, d):
    return 0. if r * d >= 1 else brentq(lambda x: (1-x)/d - x/d**2*math.log((d-(d-1)*x)/x) - r, 1e-300, 1) if r > 0 else 1.
if __name__ == '__main__':
    name = sys.argv[1]; roc, d = CASES[name]; rg, ph = continuum(2, roc, d); out = {'case': name}
    P = [ph[0]] + [np.divide(ph[j], ph[j-1], out=np.zeros_like(rg), where=ph[j-1] > 1e-6) for j in (1, 2)]
    ok = ph[1] > 1e-4; s = slice(20, int(ok.sum()))
    out['escalation_min_gap'] = [float((P[j+1]-P[j])[s].min()) for j in (0, 1)]
    out['convexity_min_2nd_diff'] = [float(np.diff(p[::40], 2)[1:].min()) for p in ph]
    if name.startswith('perfect'):
        out['closed_form_max_err'] = float(max(abs(np.interp(r, rg, ph[0]) - closed(r, d)) for r in np.linspace(.01, .99, 60)/d))
    for T in (100, 200, 400, 800):
        V, _ = exact_game(T, T // d, 2, roc, d)
        for m in range(3):
            lo, hi = np.inf, 0
            for n in ([T] if T > 200 else range(m + 1, T + 1)):
                b = np.arange(T // d + 1); N = n - m; e = V[m, n] - N*np.interp(b/N, rg, ph[m], right=0.); lo = min(lo, e.min()); hi = max(hi, e[:].max())
            out[f'm{m}_T{T}'] = dict(min_gap=float(lo), max_gap=float(hi), over_sqrtT=float(hi/T**.5), over_T34=float(hi/T**.75))
    json.dump(out, open(Path(__file__).parent / f'outputs/master_law_{name}.json', 'w'), indent=1); print(json.dumps(out))
