"""Figures and LaTeX table for the paper, generated only from archived JSON + exact computations."""
import json
from pathlib import Path
import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from master_law import *
from verify_master_law import closed
R = Path(__file__).parent; O = R/'outputs'; F = R.parent/'results/figures'; P = R.parent/'results'
BL, OR, AQ, VI, GR = '#257de0', '#f47230', '#00b894', '#6a4ce2', '#666666'
plt.rcParams.update({'font.size': 7.5, 'axes.titlesize': 8, 'axes.labelsize': 7.5, 'xtick.labelsize': 7, 'ytick.labelsize': 7, 'legend.fontsize': 7, 'savefig.dpi': 200, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.edgecolor': '#bbbbbb', 'axes.labelcolor': '#191919',
    'xtick.color': GR, 'ytick.color': GR, 'axes.grid': True, 'grid.color': '#ededed', 'grid.linewidth': .6, 'lines.linewidth': 1.8, 'legend.frameon': False, 'pdf.fonttype': 42})
fig, ax = plt.subplots(1, 3, figsize=(6.75, 2.15))
rg, ph = continuum(2); T = 200; V, _ = exact_game(T, T, 2)
for m, c in enumerate((BL, OR, AQ)):
    ax[0].plot(rg, ph[m], color=c, label=f'law, $m={m}$'); b = np.arange(0, T+1, 16); ax[0].plot(b/T, V[m, T, b]/T, 'o', ms=3.6, mfc='white', mec=c, mew=1.1)
ax[0].plot([], [], 'o', ms=3.6, mfc='white', mec=GR, label='exact, $T=200$'); ax[0].set(xlabel='budget ratio $B/T$', ylabel='worst-case loss $/T$', title='(a) Law and exact games'); ax[0].legend(handlelength=1.5, borderaxespad=.1)
rows = [r for r in json.loads((O/'oblivious_adaptive.json').read_text()) if r['rho'] == .5]; ds = np.linspace(1, 8, 60)
ax[1].plot(ds, [closed(.5/x, x) for x in ds], color=BL); ax[1].plot(ds, [closed(.5, 1)]*60, color=OR)
ax[1].plot([r['d'] for r in rows], [r['adaptive_exact'] for r in rows], 'o', ms=4, mfc='white', mec=BL); ax[1].plot([r['d'] for r in rows], [r['oblivious_exact'] for r in rows], 's', ms=4, mfc='white', mec=OR)
ax[1].text(7.9, .285, 'adaptive hazard', ha='right'); ax[1].text(7.9, .135, 'oblivious hazard', ha='right'); ax[1].set(xlabel='protection radius $d$  ($Bd/T=0.5$)', ylim=(0, .45), title='(b) Price of observability')
fr = json.loads((O/'frontier_late.json').read_text())
for k, c, l in (('perfect', BL, 'no detector'), ('roc', OR, 'detector (FPR .1, TPR .8)')):
    c0, j = map(np.array, fr[k]); s = c0 <= 2.2*c0[0]; ax[2].plot(c0[s]/c0[0], j[s], color=c, label=l)
ax[2].set(xlabel='worst-case cap / minimax value', ylabel='predicted loss $/T$', ylim=(0, .36), title='(c) Using a forecast'); ax[2].legend(handlelength=1.5, borderaxespad=.1)
fig.tight_layout(w_pad=1.2, pad=.3); fig.savefig(F/'law_overview.pdf', metadata={'CreationDate': None}); fig.savefig(F/'law_overview.png', dpi=200)
S = json.loads((O/'detector_summary.json').read_text())
fig, ax = plt.subplots(1, 3, figsize=(6.75, 2.45), width_ratios=(1, 1, 1.15)); ax[1].sharey(ax[0]); ax[1].tick_params(labelleft=False); Bs = [5, 10, 20, 40]
for a, (n, t) in zip(ax, (('deepset_pooled', '(a) Prompt injection'), ('jailbreak_pooled', '(b) Jailbreak'))):
    for p, c, l, mk in (('MasterLaw', BL, 'pacing policy (ours)', 'o'), ('BufferBlind', OR, 'buffer-blind policy', 's'), ('UniformPace+Det', AQ, 'uniform pace + detector', '^'), ('DetectorBlind', VI, 'minimax, no detector', 'D')):
        a.plot(Bs, [max(S[n]['mean_loss_pct'][f'hard1.0|m1|B{b}|{p}'][0], 1e-3) for b in Bs], marker=mk, ms=4.5, color=c, label=l)
    a.set(yscale='log', xscale='log', xlabel='audit budget $B$', title=t); a.set_xticks(Bs, [str(b) for b in Bs]); a.minorticks_off()
ax[0].set_ylabel('worst-case loss (% of horizon)')
# (c) twenty fresh splits: reduction of the mean loss against uniform pacing, per split and pooled
FR = json.loads((O/'fresh_splits.json').read_text()); LAB = [('deepset_pooled', 'injection'), ('jailbreak_pooled', 'jailbreak'), ('neural_pooled', 'injection, neural'), ('llm_monitor', 'code monitor'), ('same', 'agent, same'), ('new_agent', 'agent, new model'), ('new_attack', 'agent, new attack')]
for y, (n, l) in enumerate(LAB):
    W = [[w for w in json.loads((O/f'fresh/fresh_{n}_{s}.json').read_text())['rows'] if w['conv'] == 'conformal'] for s in range(5, 25)]
    cut = [100*(1-np.mean([w['Law'] for w in r])/np.mean([w['Uniform'] for w in r])) for r in W]; v = FR[n]['vs_Uniform']; lo, hi = v['resampling_range_2p5_97p5']; print('fig2c', n, round(v['cut'], 1), 'splits', round(min(cut), 1), round(max(cut), 1))
    ax[2].plot(cut, [y]*20, 'o', ms=3, mfc=BL, mec='none', alpha=.28); ax[2].plot([lo, hi], [y, y], color=BL, lw=1.6); ax[2].plot(v['cut'], y, 'o', ms=5, mfc=BL, mec='white', mew=.8)
ax[2].axvline(0, color=GR, lw=.9); ax[2].set_yticks(range(len(LAB)), [l for _, l in LAB]); ax[2].invert_yaxis(); ax[2].tick_params(axis='y', length=0, labelcolor='#191919'); ax[2].spines['left'].set_visible(False); ax[2].grid(axis='y', visible=False); ax[2].set(xlabel='loss below uniform pacing (%)', title='(c) Twenty fresh splits')
h, l = ax[0].get_legend_handles_labels(); [a.set_position(b) for a, b in zip(ax, ((.07, .285, .255, .625), (.345, .285, .255, .625), (.745, .285, .245, .625)))]; fig.legend(h, l, loc='lower left', bbox_to_anchor=(.055, -.02), ncol=4, handlelength=1.8, columnspacing=1.6); fig.savefig(F/'detector_audit.pdf', metadata={'CreationDate': None}); fig.savefig(F/'detector_audit.png', dpi=200)
N = [('MasterLaw', r'\textbf{Pacing policy (ours)}$^\dagger$'), ('SilentLaw', r'\textbf{Silent policy (ours)}'), ('MasterLaw-Certified', r'Pacing policy, certified ROC$^\dagger$'), ('MasterLaw-Robust', r'Pacing policy, tail ROC$^\dagger$'), ('BufferBlind', 'Buffer-blind policy'), ('UniformPace+Det', 'Uniform pace + detector'), ('FixedThreshold', 'Fixed threshold'), ('AlertGreedy', 'Alert-greedy (10\\% FPR)'), ('DetectorBlind', r'Minimax, no detector$^\dagger$'), ('UniformRandom', 'Uniform random')]
get = lambda p, c: S[c[0]]['mean_loss_pct'][f'hard{c[1]}|m{c[2]}|B20|{p}'][0]
fm = lambda v: f'{v:.1f}' if v >= 10 else f'{v:.2f}'
for fn, names in (('table_detector', ('deepset', 'deepset_pooled', 'jailbreak', 'jailbreak_pooled')), ('table_neural', ('neural', 'neural_pooled'))):
    cols = [(n, h, m) for n in names for h, m in ((1.0, 1), (1.0, 2), (.25, 1))]; best = {c: min(get(p, c) for p, _ in N) for c in cols}
    L = [' & '.join([l] + [(r'\textbf{%s}' if fm(get(p, c)) == fm(best[c]) else '%s') % fm(get(p, c)) for c in cols]) + r' \\' for p, l in N]
    (P/f'{fn}.tex').write_text('\n'.join(L) + '\n\\bottomrule\\end{tabular}'); print(fn); print('\n'.join(L))
A = json.loads((O/'agent_summary.json').read_text()); cols = [('llm_monitor', 'adaptive'), ('llm_monitor', 'stateless')] + [(c, k) for c in ('same', 'new_agent', 'new_attack') for k in ('adaptive', 'stateless', 'recorded0.1')]
val = lambda p, c: A[c[0]]['metrics'][c[1]]['mean_pct'][p]; N2 = N[:1] + [(f'SafeAdvice{e}', r'\quad + safe advice, $\epsilon=%s$$^\dagger$' % e) for e in (.1, .5)] + N[1:]; N2 = [(p, l) for p, l in N2 if p in A['same']['metrics']['adaptive']['mean_pct']]; best = {c: min(val(p, c) for p, _ in N2) for c in cols}
L = [' & '.join([l] + [(r'\textbf{%s}' if f'{val(p, c):.1f}' == f'{best[c]:.1f}' else '%s') % f'{val(p, c):.1f}' for c in cols]) + r' \\' for p, l in N2]
(P/'table_agent.tex').write_text('\n'.join(L) + '\n\\bottomrule\\end{tabular}'); print('table_agent'); print('\n'.join(L))
