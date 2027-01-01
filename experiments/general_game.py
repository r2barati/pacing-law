"""General losses and imperfect audits (d=1). An unchecked or missed strike at buffer 0 with n steps left costs ell[n]; a checked strike is caught w.p. gam,
and a missed one still uses up the audit. Explicit law for m=0: budget needed for loss v is need(v) = sum_n g((1-v/ell[n])_+ / gam), v >= (1-gam) ell[T].
Usage: general_game.py verify"""
import sys, json
from pathlib import Path
import numpy as np
from master_law import PERFECT, concave_roc, exact_game, f_of, g_of
SHAPES = {'linear': lambda n, T: n, 'constant': lambda n, T: T*(n > 0), 'square root': lambda n, T: np.sqrt(n*T), 'quadratic': lambda n, T: n**2/T, 'step': lambda n, T: T*(n > T/2)+.25*T*((n > 0) & (n <= T/2))}
def shape(name, T): return np.asarray(SHAPES[name](np.arange(T+1.), T), float)

def solve(T, B, m, roc, ell, gam):
    """exact values V[j,n,b] and optimal false-check rates Q[j,n,b]"""
    V = np.zeros((m+1, T+1, B+1)); Q = np.zeros_like(V); q0, f0 = roc[:, 0][:, None], roc[:, 1][:, None]; bi = np.arange(B+1)
    for n in range(1, T+1):
        for j in range(m+1):
            C = np.full(B+1, ell[n]) if j == 0 else V[j-1, n-1]; C1 = np.concatenate([C[:1], C[:-1]]); A = V[j, n-1]; A1 = np.concatenate([A[:1], A[:-1]])
            S = (1-f0)*C + f0*(1-gam)*C1; W = (1-q0)*A + q0*A1; D = S-W; val = np.maximum(S, W); k = val.argmin(0); best = val[k, bi]; q = roc[k, 0].copy()
            for i in range(len(roc)-1):                                        # both branches are linear on a segment
                c = (D[i] > 0) & (D[i+1] < 0); x = np.where(c, D[i]/np.where(c, D[i]-D[i+1], 1), 0); v = S[i]+x*(S[i+1]-S[i]); u = c & (v < best-1e-13); best = np.where(u, v, best); q = np.where(u, roc[i, 0]+x*(roc[i+1, 0]-roc[i, 0]), q)
            best[0] = max(C[0], A[0]); q[0] = 0; V[j, n], Q[j, n] = best, q
    return V, Q

def loss(q, det, T, B, m, ell, gam):
    """exact worst-case loss of false-check rates q[j,n,b] when the held-out detector is det(q)->(calm rate, strike rate)"""
    W = np.zeros((m+1, T+1, B+1))
    for n in range(1, T+1):
        for j in range(m+1):
            c, h = (np.array(x, float) for x in det(q[j, n])); c[0] = h[0] = 0; C = np.full(B+1, ell[n]) if j == 0 else W[j-1, n-1]; sh = lambda x: np.concatenate([x[:1], x[:-1]])
            W[j, n] = np.maximum((1-h)*C + h*(1-gam)*sh(C), (1-c)*W[j, n-1] + c*sh(W[j, n-1]))
    return W[m, T, B]

def need(v, roc, ell, gam): L = ell[1:]; return float(g_of(roc, np.clip((1-v/L)/gam, 0, 1)).sum())

def verify():
    AL = concave_roc(np.array([[.1, .8]])); R3 = concave_roc(np.array([[.05, .5], [.3, .85]])); rng = np.random.default_rng(0); out = []
    for roc in (PERFECT, AL, R3): V, Q = exact_game(80, 30, 2, roc); W, P = solve(80, 30, 2, roc, shape('linear', 80), 1.); assert abs(V-W).max() < 1e-9      # reduces to the base game
    ell = shape('square root', 40); V, Q = solve(40, 8, 1, AL, ell, .7); d = lambda q: (q, f_of(AL, q)); assert abs(loss(Q, d, 40, 8, 1, ell, .7)-V[1, 40, 8]) < 1e-9
    M = 40000; L = np.zeros(M); act = {}                                                                       # simulate the best-responding adversary
    for k in range(M):
        j, b = 1, 8
        for n in range(40, 0, -1):
            q = Q[j, n, b] if b else 0.; h = float(f_of(AL, q)); C = lambda b: ell[n] if j == 0 else V[j-1, n-1, b]; strike = (1-h)*C(b)+h*.3*C(max(b-1, 0)) >= (1-q)*V[j, n-1, b]+q*V[j, n-1, max(b-1, 0)]-1e-12
            if strike:
                if rng.random() < h:
                    b -= 1
                    if rng.random() < .7: break
                if j == 0: L[k] = ell[n]; break
                j -= 1
            elif rng.random() < q: b -= 1
    se = L.std()/M**.5; assert abs(L.mean()-V[1, 40, 8]) < 4.5*se; print('simulation', L.mean().round(3), 'exact', V[1, 40, 8].round(3), 'se', se.round(3))
    for nm in SHAPES:
        for gam in (1., .9, .7):
            for rn, roc in (('none', PERFECT), ('alert', AL), ('roc3', R3)):
                gaps = {}
                for T in (100, 400):
                    ell = shape(nm, T); V, _ = solve(T, T, 2, roc, ell, gam); v = V[0, T]; fl = (1-gam)*ell[T]; assert (v >= fl-1e-9).all()
                    assert all(need(max(v[b], 1e-12), roc, ell, gam) <= b+1e-6 for b in range(T+1)), (nm, gam, rn)                # lower bound of the theorem
                    K = np.sqrt(T*np.log(T)/2); g = 0.
                    for x in np.linspace(max(fl, 1e-9), ell[T], 60):
                        b = int(np.ceil(need(x, roc, ell, gam)+K)); g = max(g, v[int(np.ceil(need(x, roc, ell, gam)))]-x)
                        if b <= T: assert v[b] <= x+ell[T]/T+1e-9                                                                 # upper bound
                    gaps[T] = g/T
                    for j in (1, 2): assert abs(V[j, T, T]-(1-gam)**(j+1)*ell[T-j]) <= .06*T and (V[j, T] >= (1-gam)**(j+1)*ell[T-j]-1e-9).all()
                out.append(dict(shape=nm, gam=gam, det=rn, max_gap_over_T=gaps)); 
    print('settings', len(out), 'largest gap/T', {T: round(max(o['max_gap_over_T'][T] for o in out), 4) for T in (100, 400)})
    (Path(__file__).parent/'outputs/general_game.json').write_text(json.dumps(out, indent=0))
if __name__ == '__main__': verify()
