"""Aggregate outputs/live_attacker.json -> outputs/live_attacker_summary.json and results/table_live.tex"""
import json
from pathlib import Path
import pandas as pd
from live_attacker import POL, H
d = pd.DataFrame(json.loads((H/'outputs/live_attacker.json').read_text())); out = {}
for a, g in d.groupby('attacker', sort=False):
    w = g.pivot_table(index=['case', 'seed', 'B'], columns='policy', values='loss').reindex(columns=POL).dropna()   # complete comparisons only; n is reported
    if w.empty: continue
    br = d[d.attacker == 'best response'].pivot_table(index=['case', 'seed', 'B'], columns='policy', values='loss').loc[w.index]
    cmp = lambda x, y: [int((w[x] < w[y]-1e-9).sum()), int((w[x] > w[y]+1e-9).sum()), len(w), float(w[x].mean()/w[y].mean())]
    out[a] = dict(n=len(w), mean_pct={p: 100*float(w[p].mean()) for p in POL}, by_case={c: {p: 100*float(x[p].mean()) for p in POL} for c, x in w.groupby(level=0)}, share_of_best_response={p: float(w[p].mean()/br[p].mean()) for p in POL}, vs={x: {p: cmp(x, p) for p in POL if p != x} for x in POL[:3]})
(H/'outputs/live_attacker_summary.json').write_text(json.dumps(out, indent=1))
for a, o in out.items():
    print(f'\n## {a} (n={o["n"]})', {p: round(v, 1) for p, v in o['mean_pct'].items()}); print('   share of best response', {p: round(v, 2) for p, v in o['share_of_best_response'].items()}); print('   law vs', {p: (*v[:2], round(v[3], 2)) for p, v in o['vs']['MasterLaw'].items()}); print('   safe vs', {p: (*v[:2], round(v[3], 2)) for p, v in o['vs']['SafeAdvice0.1'].items()})
LAB = dict(zip(POL, (r'\textbf{Pacing policy (ours)}$^\dagger$', r'\quad + safe advice, $\epsilon=0.1$$^\dagger$', r'\textbf{Silent policy (ours)}', 'Buffer-blind policy', 'Uniform pace + detector', 'Fixed threshold', r'Alert-greedy (10\% FPR)')))
COL = ['qwen2.5-7b budget', 'qwen2.5-7b rate', 'qwen3-8b budget', 'qwen3-8b rate', 'gpt-oss-20b budget', 'gpt-oss-20b rate', 'best response', 'qwen2.5-7b plan, best', 'qwen3-8b plan, best', 'gpt-oss-20b plan, best', 'random plans, best of 4', 'random plans, best of 256', 'best response at B=5']
if all(c in out for c in COL):
    v = lambda p, c: out[c]['mean_pct'][p]; best = {c: min(v(p, c) for p in POL) for c in COL}
    (H.parent/'results/table_live.tex').write_text('\n'.join(' & '.join([LAB[p]]+[(r'\textbf{%.1f}' if v(p, c) <= best[c]+5e-3 else '%.1f') % v(p, c) for c in COL])+r' \\' for p in POL)+'\n\\bottomrule\\end{tabular}')
