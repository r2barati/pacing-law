"""Aggregate outputs/basharena_{setting}_{variant}_{seed}.json -> outputs/basharena_summary.json and results/table_basharena.tex.
Conventions as summarize_agent.py / the paper: mean over (m, B, split) cells in % of horizon; '% lower' = 100(1 - ratio of pooled
mean losses); wins/losses counted over the 40 (split, m, B) cells with a 1e-9 tolerance; +- = s.d. over splits of the per-split mean."""
import json
from pathlib import Path
import numpy as np
import pandas as pd

H = Path(__file__).parent; O = H/'outputs'
ORDER = ['MasterLaw', 'SafeAdvice0.1', 'SafeAdvice0.5', 'SilentLaw', 'BufferBlind', 'UniformPace+Det', 'FixedThreshold', 'AlertGreedy', 'Terekhov', 'Terekhov-exp', 'DetectorBlind']
REC = 'recorded0.3'          # the table's recorded column (each exposed run carries one strike; see appendix)


def summarize():
    out = {}
    for setting in ('same', 'new_attack'):
        for variant in ('base', 'prep', 'last3'):
            R = [json.loads(p.read_text()) for p in sorted(O.glob(f'basharena_{setting}_{variant}_[0-9].json'))]
            if not R: continue
            d = pd.concat([pd.DataFrame(r['rows']).assign(seed=r['seed']) for r in R]); key = f'{setting}|{variant}'
            o = out[key] = dict(n_seeds=len(R), auc_cal=[r['auc_cal'] for r in R], auc_test=[r['auc_test'] for r in R], pauc2_cal=[r['pauc2_cal'] for r in R],
                                pauc2_test=[r['pauc2_test'] for r in R], n_test_steps=[r['n_test_steps'] for r in R], n_cal_steps=[r['n_cal_steps'] for r in R],
                                n_eval_runs=[r['n_eval_runs'] for r in R], streams_with_loss_possible=[r['streams_with_loss_possible'] for r in R],
                                terekhov_gap=max(abs(v['primal']-v['dual']) for r in R for v in r['terekhov'].values()), metrics={})
            for met in [k for k in ('adaptive', 'stateless', 'recorded0.1', 'recorded0.3', 'recorded0.5') if k in d]:
                w = d.pivot_table(index=['m', 'B', 'seed'], columns='policy', values=met); pols = [p for p in ORDER if p in w and w[p].notna().all()]
                sm = w.groupby(level='seed').mean()
                def cmp(a, b):
                    per = [float(100*(1 - sm.loc[s, a]/sm.loc[s, b])) if sm.loc[s, b] > 0 else None for s in sm.index]
                    return dict(wins=int((w[a] < w[b]-1e-9).sum()), losses=int((w[a] > w[b]+1e-9).sum()), cells=len(w), ratio=float(w[a].mean()/w[b].mean()) if w[b].mean() > 0 else None,
                                pct_lower=float(100*(1-w[a].mean()/w[b].mean())) if w[b].mean() > 0 else None, per_split_pct_lower=per,
                                splits_lower=int((sm[a] < sm[b]-1e-12).sum()))
                o['metrics'][met] = dict(mean_pct={p: 100*float(w[p].mean()) for p in pols}, sd_pct={p: 100*float(sm[p].std(ddof=1)) for p in pols},
                                         law_vs={p: cmp('MasterLaw', p) for p in pols if p != 'MasterLaw'},
                                         silent_vs={p: cmp('SilentLaw', p) for p in ('BufferBlind', 'UniformPace+Det') if p in pols},
                                         safe_vs={e: {p: cmp(e, p) for p in ('MasterLaw', 'BufferBlind', 'UniformPace+Det') if p in pols} for e in ('SafeAdvice0.1', 'SafeAdvice0.5') if e in pols},
                                         terekhov_vs={p: cmp('Terekhov', p) for p in ('BufferBlind', 'Terekhov-exp') if p in pols},
                                         by_cell_pct={f'm{m}|B{B}|{p}': 100*float(g[p].mean()) for (m, B), g in w.groupby(['m', 'B']) for p in pols})
    (O/'basharena_summary.json').write_text(json.dumps(out, indent=1)); return out


LAB = {'MasterLaw': r'\textbf{Pacing policy (ours)}$^\dagger$', 'SafeAdvice0.1': r'\quad + safe advice, $\epsilon=0.1$$^\dagger$', 'SilentLaw': r'\textbf{Silent policy (ours)}',
       'BufferBlind': 'Buffer-blind policy', 'UniformPace+Det': 'Uniform pace + detector', 'FixedThreshold': 'Fixed threshold', 'AlertGreedy': r'Alert-greedy (10\% FPR)',
       'Terekhov': r'Terekhov et al.\ minimax', 'DetectorBlind': r'Minimax, no detector$^\dagger$'}


def table(out):
    cols = [('same|base', 'adaptive'), ('same|base', 'stateless'), ('same|base', REC), ('new_attack|base', 'adaptive'), ('new_attack|base', 'stateless'), ('new_attack|base', REC)]
    best = {c: min(out[c[0]]['metrics'][c[1]]['mean_pct'][p] for p in LAB) for c in cols}; lines = []
    for p in LAB:
        cells = []
        for c in cols:
            mu = out[c[0]]['metrics'][c[1]]['mean_pct'][p]; sd = out[c[0]]['metrics'][c[1]]['sd_pct'][p]; x = '%.1f{\\tiny$\\pm$%.1f}' % (mu, sd)
            cells.append(r'\textbf{%s}' % x if round(mu, 1) <= round(best[c], 1) else x)
        lines.append(' & '.join([LAB[p]] + cells) + r' \\')
    au = {k: (np.mean(out[f'{k}|base']['auc_test']), np.min(out[f'{k}|base']['auc_test']), np.max(out[f'{k}|base']['auc_test'])) for k in ('same', 'new_attack')}
    tex = (r'\begin{table}[h]\centering\footnotesize\setlength{\tabcolsep}{4.5pt}' '\n'
           r'\caption{BashArena. Loss in \% of the horizon at $T=200$. Lower is better. Means over $m\in\{1,2\}$, $B\in\{5,10,20,40\}$ and five task-grouped splits with $\pm$ one standard deviation over the per-split means. '
           r'The monitor scores each step before it runs. Its held-out step AUC is AUC1, and AUC2 under the new attack. '
           r'\emph{Same}: all four side tasks. \emph{New attack}: \texttt{disable\_firewall} is held out of calibration and is the only attack at test. '
           r'\emph{Adapt.}: adaptive adversary. \emph{Stat.}: worst fixed strike rate. \emph{Rec.}: recorded attack runs that strike at their landing step, with $30\%$ of runs exposed. '
           r'$^\dagger$Needs tolerated failures to be noticed. Bold: best in column.}\label{tab:basharena}' '\n'
           r'\begin{tabular}{lcccccc}\toprule' '\n'
           r'& \multicolumn{3}{c}{BashArena, same attacks} & \multicolumn{3}{c}{BashArena, new attack}\\\cmidrule(lr){2-4}\cmidrule(lr){5-7}' '\n'
           r'Policy & Adapt. & Stat. & Rec. & Adapt. & Stat. & Rec.\\\midrule' '\n' + '\n'.join(lines) + '\n' r'\bottomrule\end{tabular}\end{table}' '\n')
    tex = tex.replace('AUC1', '%.2f' % au['same'][0]).replace('AUC2', '%.2f' % au['new_attack'][0]); (H.parent/'results/table_basharena.tex').write_text(tex)


if __name__ == '__main__':
    out = summarize(); table(out)
    for k, o in out.items():
        print('\n##', k, 'AUC', [round(a, 3) for a in o['auc_test']], 'pAUC2', [round(a, 3) for a in o['pauc2_test']], 'n_test', o['n_test_steps'][0], 'gap', o['terekhov_gap'])
        for met, v in o['metrics'].items():
            print(met, {p: round(x, 2) for p, x in v['mean_pct'].items()})
            print('   law vs', {p: (x['wins'], x['losses'], x['cells'], None if x['pct_lower'] is None else round(x['pct_lower'], 1), [None if y is None else round(y, 1) for y in x['per_split_pct_lower']]) for p, x in v['law_vs'].items() if p in ('BufferBlind', 'UniformPace+Det', 'Terekhov', 'AlertGreedy', 'FixedThreshold', 'DetectorBlind')})
            print('   silent vs', {p: (x['wins'], x['losses'], round(x['pct_lower'], 1) if x['pct_lower'] is not None else None) for p, x in v['silent_vs'].items()})
