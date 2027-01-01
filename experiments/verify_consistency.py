"""The exact policy, the formula and uniform pacing must lose the same wherever they are computed.
1. Archived losses: exp_fresh_splits.py against exp_policy_gap.py on the same splits, buffers and budgets (T = 200).
2. Solvers: master_law.py against the package, on values and check rates."""
import json, sys
from pathlib import Path
import numpy as np
import master_law as L

H = Path(__file__).parent; O = H/'outputs'; n = 0; bad = []
for p in sorted((O/'gap').glob('gap_*.json')):
    g = json.loads(p.read_text()); f = O/f"fresh/fresh_{g['name']}_{g['seed']}.json"
    if not f.exists(): continue                                 # seeds 0-4 belong to the main tables
    fresh = {(r['m'], r['B']): r for r in json.loads(f.read_text())['rows'] if r['conv'] == 'conformal'}
    for r in g['held_out']:
        if r['T'] != 200: continue
        n += 1
        for a, b in (('Law', 'Exact'), ('LawODE', 'Formula'), ('Uniform', 'Uniform')):
            d = abs(fresh[r['m'], r['B']][a]-r[b])
            if not d <= 1e-7: bad.append((g['name'], g['seed'], r['m'], r['B'], b, d))
assert n == 1120, n
print(*bad, sep='\n')
sys.path[:0] = [str(H.parent/'src'), str(H.parent/'package/src')]
import pacing_law as P

rng = np.random.default_rng(0); gap = 0.
for _ in range(30):
    roc = L.concave_roc(np.sort(rng.random((rng.integers(1, 12), 2)), axis=1)); d = int(rng.integers(1, 4))
    for x, y in zip(L.exact_game(120, 30, 2, roc, d), P.exact_game(120, 30, 2, roc, d)): gap = max(gap, float(abs(x-y).max()))
print(f'{n} matched cells, {len(bad)} differ; solver and package differ by at most {gap:.1e}')
if bad or gap > 1e-9: sys.exit('FAILED')
