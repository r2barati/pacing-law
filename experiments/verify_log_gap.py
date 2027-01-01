"""Second-order term. (1) quarter law: V_m(T,B) = U_m(T, B - (1/4) ln T + O(1)) for B = rT; we report the budget shift c(T) solving
V_m(T,B)=U_m(T,B-c) and its growth per unit ln T (predicted 1/4). (2) Lemmas used in the proof of the logarithmic bound (f(q)=q, d=1):
theta_m = (1-P_m-r)/P_m >= (2/(2+3m)) sqrt(r), and theta_m'=(1+theta_m)/(1-r) (1/theta_m - 1/theta_{m-1} - 1).
Usage: verify_log_gap.py CASE  with CASE in none1 none4 alert roc3 | lemmas"""
import sys, json
from pathlib import Path
import numpy as np
from master_law import *
CASES = dict(none1=(PERFECT, 1), none4=(PERFECT, 4), alert=(concave_roc(np.array([[.1, .8]])), 1), roc3=(concave_roc(np.array([[.05, .5], [.3, .85]])), 2)); O = Path(__file__).parent/'outputs'
if sys.argv[1] != 'lemmas':
    roc, d = CASES[sys.argv[1]]; rg, ph = continuum(2, roc, d, M=16000, K=6000); out = []
    for r in (.1, .25, .5):
        S = {m: {} for m in range(3)}
        for T in (400, 800, 1600, 3200):
            B = int(round(r*T/d)); V, _ = exact_game(T, B, 2, roc, d)
            for m in range(3): x = np.interp(V[m, T, B]/T, ph[m][::-1], rg[::-1]); S[m][T] = float(B - T*x)
        for m in range(3):
            s = S[m]; slope = (s[3200]-s[800])/np.log(4); out.append(dict(r_scaled=r, m=m, shift=s, slope_per_lnT=slope)); print(sys.argv[1], r, m, {k: round(v, 3) for k, v in s.items()}, 'slope', round(slope, 4), flush=True)
    (O/f'log_gap_{sys.argv[1]}.json').write_text(json.dumps(out, indent=1))
else:
    r = np.geomspace(1e-7, 1-1e-6, 400001); lo, hi = np.zeros_like(r), np.ones_like(r)      # theta_0 = -ln phi_0 by bisection
    for _ in range(80): x = (lo+hi)/2; up = 1-x+x*np.log(np.maximum(x, 1e-300)) > r; lo, hi = np.where(up, x, lo), np.where(up, hi, x)
    prev = -np.log(np.maximum((lo+hi)/2, 1e-300)); res = [dict(m=0, min_ratio=float((prev/np.sqrt(r)).min()))]; assert res[0]['min_ratio'] >= 1-1e-6; t = np.sqrt(2)
    for m in (1, 2, 3, 4):
        t = -1/t + np.sqrt(1/t**2+2); th = np.empty_like(r); th[0] = t*np.sqrt(r[0]); w = th[0]**2     # integrate w=theta^2 (regular at 0)
        F = lambda ri, w, p: 2*(1+np.sqrt(w))/(1-ri)*(1-np.sqrt(w)/p-np.sqrt(w))
        for i in range(len(r)-1):
            h = r[i+1]-r[i]; k1 = F(r[i], w, prev[i]); k2 = F(r[i+1], max(w+h*k1, 1e-300), prev[i+1]); w = max(w+h*(k1+k2)/2, 1e-300); th[i+1] = w**.5
        c = 2/(2+3*m); k = r < .999; res.append(dict(m=m, min_ratio=float((th/np.sqrt(r))[k].min()), c_m=c)); assert (th[k] >= c*np.sqrt(r[k])).all()
        rg, ph = continuum(m); P = ph[m]/ph[m-1]; s = (rg > .02) & (rg < .9); chk = np.interp(rg[s], r, th); res[-1]['ode_vs_law_err'] = float(abs((1-P[s]-rg[s])/P[s]-chk).max()); prev = th
    print(res); (O/'log_gap_lemmas.json').write_text(json.dumps(res, indent=1))
