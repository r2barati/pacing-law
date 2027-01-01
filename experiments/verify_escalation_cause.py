"""Why vigilance escalates, and what noticing tolerated failures is worth.
(1) If the loss does not depend on remaining time, a buffer causes no escalation: V_m(n,b)=C(n-m-1,b)/C(n,b) and the check
    rate is b/n at every buffer level (von Stengel 2016, Theorem 1, zero penalty). (2) With loss = remaining horizon,
    escalation is strict. (3) A policy that never reads the buffer is playable when failures go unnoticed, so its exact
    worst-case loss bounds the uninformed value from above, and V_m bounds it from below."""
import json
from math import comb
from pathlib import Path
import numpy as np
from master_law import *

def const_loss(T, M):
    V = np.zeros((M+1, T+1, T+1)); Q = np.zeros_like(V)
    for m in range(M+1):
        for n in range(1, T+1):
            for b in range(T+1):
                L = 1. if m == 0 else V[m-1, n-1, b]; A = V[m, n-1, b]
                if b == 0: V[m, n, b] = max(L, A); continue
                C = V[m, n-1, b-1]; den = L+C-A; q = min(1, max(0, (L-A)/den)) if den > 1e-15 else 0.
                V[m, n, b] = max((1-q)*L, A+q*(C-A)); Q[m, n, b] = q
    return V, Q

T = 60; V, Q = const_loss(T, 2)
ev = max(abs(V[m, n, b] - (comb(n-m-1, b)/comb(n, b) if n > m else 0)) for m in range(3) for n in range(1, T+1) for b in range(n+1))
eq = max(abs(Q[m, n, b] - b/n) for m in range(3) for n in range(m+1, T+1) for b in range(1, n-m))
V, Q = exact_game(T, T, 2); strict = all(Q[0, n, b] > Q[1, n, b] > Q[2, n, b] for n in range(6, T+1) for b in range(1, n-3))
out = dict(const_loss_value_err=ev, const_loss_rate_err=eq, time_loss_strict_escalation=bool(strict), noticing=[])
assert ev < 1e-12 and eq < 1e-12 and strict
T = 200; ALERT = concave_roc(np.array([[.1, .8]]))
for name, roc in (('none', PERFECT), ('alert', ALERT)):
    for m in (1, 2):
        for B in (10, 20, 40):
            V, Q = exact_game(T, B, m, roc)
            blind = [evaluate(lambda j, n, b, k=k: (Q[k, n, b], f_of(roc, Q[k, n, b])), T, B, m) for k in range(m+1)]
            out['noticing'].append(dict(detector=name, m=m, B=B, informed=V[m, T, B]/T, buffer_free=[x/T for x in blind], ratio=min(blind)/V[m, T, B]))
            assert min(blind) >= V[m, T, B]-1e-9
(Path(__file__).parent/'outputs/escalation_cause.json').write_text(json.dumps(out, indent=1))
print(ev, eq, strict); [print({k: np.round(v, 4) if not isinstance(v, str) else v for k, v in r.items()}) for r in out['noticing']]
