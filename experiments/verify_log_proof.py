"""Checks every inequality used in the proof of the logarithmic bound (no detector, d=1). M=(m+1)^2, theta=(q-r)/(1-q), q=1-phi_m/phi_{m-1}.
 L1 theta_m>=sqrt(r)/(m+1)  L2 0<=q'<=1/theta  L3 phi''<=|phi'|(1+theta)/(theta^2(1-r))  L4 (1-r)(1+theta)<=2  L5 phi_m>=1-(m+1)sqrt(2r)
 S  one-step inequality (1-q)U(n-1,x)+q U(n-1,x-1+7M/(x-1)) <= U(n,x) for x>=14M+1, n-1-x>=4M
 D  direct bound V_m(n,b) <= n-sqrt(bn)/8 for 1<=b<=n, bn>=4 (checked at m=0, the largest value).
phi_m comes from phi_m'/phi_m=-(1+theta)/(theta(1-r)) and the theta ODE, integrated in u=sqrt(r) at tolerance 1e-12."""
import json
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from master_law import *
MM = 3; t = [np.sqrt(2)]; [t.append(-1/t[-1]+np.sqrt(1/t[-1]**2+2)) for _ in range(MM)]
def rhs(u, y):                                                            # y = (k_m = theta_m/u, log phi_m); r=u^2
    k, r = y[:MM+1], u*u; th = k*u; inv = np.concatenate([[-1.], 1/th[:-1]]); dth = (1+th)/(1-r)*(1/th-inv-1)*2*u
    return np.concatenate([(dth-k)/u, -(1+th)/(th*(1-r))*2*u])
u0 = 1e-5; s = solve_ivp(rhs, (u0, np.sqrt(1-1e-5)), np.concatenate([t, -np.cumsum(t)*0 - np.array([2*u0/a for a in t])]), method='LSODA', rtol=1e-12, atol=1e-13, dense_output=True)
def get(m, r): y = s.sol(np.sqrt(r)); th = y[m]*np.sqrt(r); return th, np.exp(y[MM+1+m]), (r+th)/(1+th)
r = np.concatenate([np.geomspace(1e-8, .1, 20000), np.linspace(.1, 1-2e-5, 40000)]); out = {}
x0 = np.exp(-get(0, r)[0]); out['phi0_err'] = float(abs(x0-get(0, r)[1]).max()); out['implicit_err'] = float(abs(1-x0+x0*np.log(x0)-r).max())
rg, ph = continuum(2, M=16000, K=6000); g = (rg > .01) & (rg < .95); out['ode_vs_law'] = [float(abs(get(m, rg[g])[1]-ph[m][g]).max()) for m in range(3)]
rng = np.random.default_rng(0)
for m in range(MM+1):
    M = (m+1)**2; th, p, q = get(m, r); dq = 1/(1+th)*(1/th - (1/get(m-1, r)[0] if m else -1)); dp = p/(q-r); ddp = dq*dp/(q-r)
    m1, l2, l3 = (th/np.sqrt(r)*(m+1)).min(), (dq*th).max(), (ddp*th**2*(1-r)/dp/(1+th)).max(); l4, l5 = ((1-r)*(1+th)).max(), ((1-p)/np.sqrt(2*r)/(m+1)).max()
    assert m1 >= 1-1e-6 and l2 <= 1+1e-6 and dq.min() >= 0 and l3 <= 1+1e-6 and l4 <= 2 and l5 <= 1+1e-6
    n = np.exp(rng.uniform(np.log(18*M+4), np.log(3e5), 400000)); lo, hi = 14*M+1, n-1-4*M; k = hi > lo; n, lo2, hi = n[k], lo, hi[k]
    x = np.where(rng.random(len(n)) < .5, lo2*(hi/lo2)**rng.random(len(n)), hi-(hi-lo2)*rng.random(len(n))**4); U = lambda n, x: n*get(m, x/n)[1]
    q = get(m, x/n)[2]; D = get(m, x/(n-1)); D = D[1]/(D[2]-x/(n-1)); need = (1-q)*U(n-1, x)+q*U(n-1, x-1)-U(n, x); used = need*(x-1)/(q*D*M); gap = need - q*(U(n-1, x-1)-U(n-1, x-1+7*M/(x-1)))
    big = q*D*M/(x-1) > 1e-7; assert (gap[big] <= 0).all(); out[f'm{m}'] = dict(L1=float(m1), L2=float(l2), L3=float(l3), L4=float(l4), L5=float(l5), step_const_used=float(used[big].max()), step_const_allowed=7, n_step=int(big.sum()))
V, _ = exact_game(300, 300, 0); n, b = np.meshgrid(np.arange(1, 301), np.arange(1, 301), indexing='ij'); k = (b <= n) & (b*n >= 4); out['direct_max_ratio'] = float((np.sqrt(b*n)/8/(n-V[0, n, b]))[k].max()); assert out['direct_max_ratio'] <= 1
print(json.dumps(out, indent=1)); (Path(__file__).parent/'outputs/log_proof.json').write_text(json.dumps(out, indent=1))
