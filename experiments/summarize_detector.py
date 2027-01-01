"""Aggregate detector-audit JSONs -> outputs/detector_summary.json and a printed table."""
import json, glob
from pathlib import Path
import numpy as np, pandas as pd
O = Path(__file__).parent/'outputs'; out = {}
for name in ('deepset', 'jailbreak', 'deepset_pooled', 'jailbreak_pooled', 'neural', 'neural_pooled'):
    R, auc = [], []
    for f in sorted(O.glob(f'detector_audit_{name}_[0-9].json')):
        for s, r in json.loads(f.read_text()).items(): R.append(pd.DataFrame(r['rows']).assign(seed=int(s))); auc.append(r['auc_test'])
    d = pd.concat(R); o = out[name] = {'n_seeds': len(auc), 'auc': [min(auc), max(auc)], 'mean_loss_pct': {}, 'vs': {}}
    for (h, m, B, p), g in d.groupby(['hard', 'm', 'B', 'policy']): o['mean_loss_pct'][f'hard{h}|m{m}|B{B}|{p}'] = [100*g.adv.mean(), None if g.unif.isna().all() else 100*g.unif.mean()]
    w = d.pivot_table(index=['hard', 'm', 'B', 'seed'], columns='policy', values='adv')
    for h in (1., .5, .25):
        for ms, lab in (((0, 1, 2), 'all'), ((1, 2), 'm>=1')):
            z = w.loc[h]; z = z[z.index.get_level_values('m').isin(ms)]
            for b in ('BufferBlind', 'DetectorBlind', 'UniformPace+Det', 'FixedThreshold', 'AlertGreedy', 'MasterLaw-Certified'):
                o['vs'][f'hard{h}|{lab}|{b}'] = dict(wins=int((z.MasterLaw < z[b]-1e-9).sum()), losses=int((z.MasterLaw > z[b]+1e-9).sum()), cells=len(z), ratio_of_mean=float(z.MasterLaw.mean()/z[b].mean()))
            for b in ('BufferBlind', 'UniformPace+Det', 'FixedThreshold', 'AlertGreedy', 'MasterLaw'):   # silent law vs policies
                o['vs'][f'hard{h}|{lab}|Silent-vs-{b}'] = dict(wins=int((z.SilentLaw < z[b]-1e-9).sum()), losses=int((z.SilentLaw > z[b]+1e-9).sum()), cells=len(z), ratio_of_mean=float(z.SilentLaw.mean()/z[b].mean()))
    z = w.loc[1.0]; o['certificate_holds'] = float((z['MasterLaw-Certified'] <= z['CertifiedBound']+1e-9).mean())
    print(name, 'AUC', np.round(o['auc'], 3), 'certificate holds', o['certificate_holds'])
    for h in (1., .25): print('  hard', h, {k.split('|', 1)[1]: (v['wins'], v['losses'], v['cells'], round(v['ratio_of_mean'], 2)) for k, v in o['vs'].items() if k.startswith(f'hard{h}|')})
(O/'detector_summary.json').write_text(json.dumps(out, indent=1))
