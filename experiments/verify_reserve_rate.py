"""Reserve bound: V_m(T,B) <= U_m(T,B-K)+1 <= T phi_m(B/T) + KT/B + 1 for B>=K=(m+1)+sqrt(T ln T/2) (proved in lean/PacingLaw/Reserve.lean); and how the true gap scales for B=rT."""
import json
from pathlib import Path
import numpy as np
from master_law import *
AL = concave_roc(np.array([[.1, .8]])); out = []; n_checked = 0
for name, roc, d in (('none', PERFECT, 1), ('none', PERFECT, 4), ('alert', AL, 1)):
    rg, ph = continuum(2, roc, d)
    for r in (.1, .4):
        gaps = {m: {} for m in range(3)}
        for T in (100, 200, 400, 800, 1600):
            B = int(round(r*T/d)); V, _ = exact_game(T, B, 2, roc, d)
            for m in range(3):
                K = (m+1) + np.sqrt(T*np.log(T)/2); U = lambda b: T*np.interp(b/T, rg, ph[m], right=0.); v = V[m, T, B]; gaps[m][T] = float(v-U(B))
                if B >= K: n_checked += 1; assert v <= U(B-K)+1+1e-6 and U(B-K) <= U(B)+K*T/B+1e-6
        for m in range(3): out.append(dict(det=name, d=d, r_scaled=r, m=m, gap=gaps[m])); print(name, d, r, m, {T: round(g, 3) for T, g in gaps[m].items()})
(Path(__file__).parent/'outputs/reserve_rate.json').write_text(json.dumps(out, indent=1))
print('reserve bound checked in', n_checked, 'games'); assert n_checked
