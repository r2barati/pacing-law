"""Real monitors with audits that miss and with other loss shapes. T=200, B in {10,20,40}, m in {1,2}; exact worst-case loss on held-out scores, as a share of ell(T).
Usage: exp_general_agents.py CASE SEED | summarize.  Law (matched): solved for the true loss and miss rate. Law (base): solved for linear loss and perfect audits."""
import sys, json
import numpy as np
from general_game import *
O = Path(__file__).parent/'outputs'; T = 200; SET = [('linear', 1.), ('linear', .9), ('linear', .8), ('linear', .6), ('constant', 1.), ('square root', 1.), ('quadratic', 1.), ('step', 1.)]; POL = ['law, matched', 'law, base', 'buffer-blind, matched', 'uniform pace + detector']
if sys.argv[1] != 'summarize':
    from exp_agent_runs import monitor
    case, seed = sys.argv[1], int(sys.argv[2]); roc, det, *_ = monitor(case, seed); rows = []; m = 2
    for B in (10, 20, 40):
        base = solve(T, B, m, roc, shape('linear', T), 1.)[1]; up = np.broadcast_to(np.minimum(1, np.arange(B+1)[None]/np.maximum(np.arange(T+1), 1)[:, None]), base.shape)
        for nm, gam in SET:
            ell = shape(nm, T); Q = solve(T, B, m, roc, ell, gam)[1]
            for M in (1, 2):
                for p, q in zip(POL, (Q, base, np.broadcast_to(Q[0], Q.shape), up)): rows.append(dict(case=case, seed=seed, B=B, m=M, shape=nm, gam=gam, policy=p, loss=loss(q, det, T, B, M, ell, gam)/ell[T]))
    (O/f'general_agents_{case}_{seed}.json').write_text(json.dumps(rows, indent=0))
else:
    import pandas as pd
    d = pd.concat([pd.DataFrame(json.loads(p.read_text())) for p in sorted(O.glob('general_agents_*_[0-9].json'))]); out = []
    for nm, gam in SET:
        w = d[(d['shape'] == nm) & (d.gam == gam)].pivot_table(index=['case', 'seed', 'B', 'm'], columns='policy', values='loss'); a = w[POL[0]]
        out.append(dict(shape=nm, gam=gam, n=len(w), mean_pct={p: 100*float(w[p].mean()) for p in POL}, wins={p: [int((a < w[p]-1e-9).sum()), int((a > w[p]+1e-9).sum())] for p in POL[1:]})); print(nm, gam, len(w), {p: round(v, 1) for p, v in out[-1]['mean_pct'].items()}, out[-1]['wins'])
    LAB = [r'Linear, $\gamma=1$', r'Linear, $\gamma=0.9$', r'Linear, $\gamma=0.8$', r'Linear, $\gamma=0.6$', 'Constant', r'Square root', r'Quadratic', 'Step at $T/2$']
    (O.parent.parent/'results/table_general.tex').write_text('\n'.join(' & '.join([l]+[(r'\textbf{%.1f}' if v <= min(o['mean_pct'].values())+5e-3 else '%.1f') % v for v in o['mean_pct'].values()])+r' \\' for l, o in zip(LAB, out))+'\n\\bottomrule\\end{tabular}')
    (O/'general_agents_summary.json').write_text(json.dumps(out, indent=1))
