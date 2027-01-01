"""Aggregate agent_runs JSONs -> outputs/agent_summary.json"""
import json
from pathlib import Path
import pandas as pd
O = Path(__file__).parent/'outputs'; out = {}; ORDER = ['MasterLaw', 'SafeAdvice0.1', 'SafeAdvice0.5', 'SilentLaw', 'BufferBlind', 'UniformPace+Det', 'FixedThreshold', 'AlertGreedy', 'DetectorBlind']
for c in ('llm_monitor', 'same', 'new_agent', 'new_attack'):
    R = [json.loads(p.read_text()) for p in sorted(O.glob(f'agent_runs_{c}_[0-9].json'))]; d = pd.concat([pd.DataFrame(r['rows']).assign(seed=r['seed']) for r in R]); o = out[c] = dict(n_seeds=len(R), auc_test=[r['auc_test'] for r in R], n_test=[r['n_test'] for r in R], metrics={})
    for met in [k for k in ('adaptive', 'stateless', 'recorded0.1', 'recorded0.3') if k in d]:
        w = d.pivot_table(index=['m', 'B', 'seed'], columns='policy', values=met); cmp = lambda a, b: [int((w[a] < w[b]-1e-9).sum()), int((w[a] > w[b]+1e-9).sum()), len(w), float(w[a].mean()/w[b].mean())]
        o['metrics'][met] = dict(mean_pct={p: 100*float(w[p].mean()) for p in ORDER}, law_vs={p: cmp('MasterLaw', p) for p in ORDER[1:]}, safe_vs={e: {p: cmp(e, p) for p in ORDER if p != e} for e in ORDER[1:3]}, silent_vs={p: cmp('SilentLaw', p) for p in ORDER[4:8]}, by_cell_pct={f'm{m}|B{B}|{p}': 100*float(g[p].mean()) for (m, B), g in w.groupby(['m', 'B']) for p in ORDER})
(O/'agent_summary.json').write_text(json.dumps(out, indent=1))
if __name__ == '__main__':
    for c, o in out.items():
        print('\n##', c, 'AUC', [round(a, 3) for a in o['auc_test']], 'n_test', o['n_test'][0])
        for k, v in o['metrics'].items():
            print(k, {p: round(x, 2) for p, x in v['mean_pct'].items()}); print('   law  vs', {p: (*x[:3], round(x[3], 2)) for p, x in v['law_vs'].items()}); print('   silent vs', {p: (*x[:3], round(x[3], 2)) for p, x in v['silent_vs'].items()})
