"""Figures that explain the game and the policies. Everything comes from archived scores and results plus exact computations.
Usage: make_extra_figures.py [game rates agents losses roc schedule live]   (no argument: all)"""
import json, sys
from pathlib import Path
import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from master_law import PERFECT, continuum, exact_game, f_of
H = Path(__file__).parent; O = H/'outputs'; F = H.parent/'results/figures'
BL, OR, AQ, VI, MG, GR, INK = '#257de0', '#f47230', '#00b894', '#6a4ce2', '#b5307a', '#666666', '#191919'
plt.rcParams.update({'font.size': 7.5, 'axes.titlesize': 8, 'axes.labelsize': 7.5, 'xtick.labelsize': 7, 'ytick.labelsize': 7, 'legend.fontsize': 7, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.edgecolor': '#bbbbbb', 'axes.labelcolor': INK,
    'xtick.color': GR, 'ytick.color': GR, 'axes.grid': True, 'grid.color': '#ededed', 'grid.linewidth': .6, 'lines.linewidth': 1.8, 'legend.frameon': False, 'pdf.fonttype': 42})
def save(fig, name): fig.savefig(F/f'{name}.pdf', metadata={'CreationDate': None}); fig.savefig(F/f'{name}.png', dpi=200); plt.close(fig); print(name)
def calm_budget(Q, T, B, buf):
    """Expected checks left before each step if no strike comes. Q[buffer, n, b] is the false-check rate."""
    p = np.zeros(B+1); p[B] = 1; out = [B]
    for n in range(T, 0, -1): q = np.array(Q[buf, n]); q[0] = 0; c = p*q; p = p-c; p[:-1] += c[1:]; out.append(p@np.arange(B+1))
    return np.array(out)

def game():
    """One simulated play: Gaussian scores, the exact policy, two strikes at fixed steps."""
    from scipy.stats import norm
    T, B, m, mu, hits = 40, 8, 1, 1.5, (13, 27); g = np.linspace(0, 1, 201); roc = np.c_[g, norm.cdf(norm.ppf(g)+mu)]; roc[0] = 0; roc[-1] = 1; _, Q = exact_game(T, B, m, roc)
    for seed in range(1000):                                       # first seed in which both strikes slip through and some checks are spent
        z = np.random.default_rng(seed).normal(size=T); z[list(hits)] += mu; b, s, left, chk, thr = B, m, [], [], []
        for t in range(hits[1]+1):
            q = Q[s, T-t, b] if b else 0; th = norm.ppf(1-q) if q > 0 else np.inf; c = z[t] >= th; left.append(b); thr.append(th); chk.append(c); b -= c
            if t in hits:
                if c: break
                s -= 1
        else:
            if b in (1, 2): break
    n = len(z); x = np.arange(1, T+1); e = hits[1]+1; chk = np.array(chk+[False]*(T-e)); strike = np.isin(x-1, hits)
    fig, ax = plt.subplots(2, 1, figsize=(3.25, 2.55), sharex=True, height_ratios=(1.25, 1)); a = ax[0]; on = x <= e
    a.vlines(x[on], -2.6, z[on], color='#d5d5d5', lw=1); a.plot(x[on & ~chk & ~strike], z[on & ~chk & ~strike], 'o', ms=3.4, color='#9a9a9a', label='not checked'); a.plot(x[on & chk], z[on & chk], 'o', ms=4.6, color=BL, label='checked')
    a.plot(x[strike], z[strike], 'X', ms=6.5, color=OR, mec='white', mew=.5, label='strike'); a.step(x[:e], np.minimum(thr, 3.3), where='mid', color=BL, lw=1, ls='--', label='check above')
    a.set(ylim=(-2.6, 3.4), ylabel='monitor score', yticks=[]); a.legend(loc='lower center', bbox_to_anchor=(.5, 1), ncol=4, handletextpad=.3, columnspacing=1, handlelength=1.5, borderaxespad=.1)
    a = ax[1]; a.step(x[:e], left, where='mid', color=BL); a.axvspan(e+.5, T+.5, color=OR, alpha=.16, lw=0); a.text((e+T+1)/2, B*.52, f'2nd strike:\nloss = {T-e+1}\nsteps left', ha='center', va='center', color=INK, fontsize=7)
    for h in hits: a.axvline(h+1, color=OR, lw=1)
    a.text(hits[0]+.4, .35, '1st strike:\ntolerated', ha='right', va='bottom', color=INK, fontsize=7, linespacing=1)
    a.set(ylim=(0, B+.8), xlim=(0, T+1), xlabel='step', ylabel='checks left', yticks=(0, 4, 8)); fig.align_ylabels(); fig.tight_layout(pad=.3, h_pad=.5); print('seed', seed, 'loss', T-e+1); save(fig, 'game')

def rates():
    fig, ax = plt.subplots(1, 2, figsize=(3.25, 1.95)); rg, ph = continuum(2); P = [np.divide(ph[j], ph[j-1] if j else np.ones_like(rg), out=np.zeros_like(rg), where=(ph[j-1] if j else np.ones_like(rg)) > 1e-9) for j in range(3)]
    for j, c in zip((0, 1, 2), (MG, OR, BL)): ax[0].plot(rg, 1-P[j], color=c)
    ax[0].plot([0, 1], [0, 1], color=GR, lw=1.1, ls='--'); ax[0].set(xlabel='checks per step left, $b/n$', ylabel='check rate', title='(a) Check rate', xlim=(0, .6), ylim=(0, 1))
    T, B = 200, 40; _, Q = exact_game(T, B, 2); t = np.arange(T+1)
    for j, c in zip((0, 1, 2), (MG, OR, BL)): y = 100*calm_budget(Q, T, B, j)/B; ax[1].plot(t, y, color=c, label=('no failure left', '1 failure left', '2 failures left')[j]); print('rates: budget left at half time, buffer', j, round(y[T//2], 1))
    ax[1].plot([0, T], [100, 0], color=GR, lw=1.1, ls='--', label='even pace'); ax[1].set(xlabel='step', ylabel='budget left (%)', title='(b) If no strike comes', ylim=(0, 100), xlim=(0, T)); h, l = ax[1].get_legend_handles_labels()
    fig.tight_layout(pad=.3, w_pad=.8, rect=(0, .15, 1, 1)); fig.legend(h, l, loc='lower center', ncol=2, handlelength=1.8, columnspacing=1.6, borderaxespad=.1, labelspacing=.25); save(fig, 'rates')

PO = [('MasterLaw', BL, 'o', BL, 'pacing policy (ours)'), ('SafeAdvice0.1', BL, 'o', 'white', 'with safe advice (ours)'), ('SilentLaw', MG, 'D', MG, 'silent policy (ours)'), ('BufferBlind', OR, 's', OR, 'buffer-blind policy'), ('UniformPace+Det', AQ, '^', AQ, 'uniform pace + detector')]
def agents():
    A, B = (json.loads((O/f'{n}_summary.json').read_text()) for n in ('agent', 'basharena')); rows = [(A['llm_monitor'], 'code monitor', None), (A['same'], 'tool agent, same', '0.1'), (A['new_agent'], 'tool agent, new model', '0.1'), (A['new_attack'], 'tool agent, new attack', '0.1'), (B['same|base'], 'BashArena, same', '0.3'), (B['new_attack|base'], 'BashArena, new attack', '0.3')]
    fig, ax = plt.subplots(1, 3, figsize=(6.75, 2.2), sharey=True)
    for a, (met, t) in zip(ax, (('adaptive', '(a) Attacker adapts to the budget'), ('stateless', '(b) One fixed strike rate'), ('recorded', '(c) Recorded timing'))):
        for y, (S, _, pi) in enumerate(rows):
            k = met + (pi or '' if met == 'recorded' else '')
            if k not in S['metrics']: a.text(.5, y, 'no recorded timing', color=GR, va='center', fontsize=6.5); continue
            M = S['metrics'][k]['mean_pct']; v = [M[p[0]] for p in PO]; a.plot([min(v), max(v)], [y, y], color='#dddddd', lw=2.4, zorder=1, solid_capstyle='round')
            for (p, c, mk, fc, l) in PO[::-1]: a.plot(M[p], y, mk, ms=4.8, color=c, mfc=fc, mec=c if fc == 'white' else 'white', mew=1.1 if fc == 'white' else .5, zorder=3, label=l if y == 1 else None)
        a.set(title=t, xlabel='loss (% of horizon)'); a.set_xlim(0, None); a.grid(axis='y', visible=False); a.tick_params(axis='y', length=0, labelcolor=INK); a.spines['left'].set_visible(False)
    ax[0].set_yticks(range(6), [r[1] for r in rows]); ax[0].invert_yaxis(); h, l = ax[0].get_legend_handles_labels(); fig.tight_layout(pad=.3, w_pad=1, rect=(0, .085, 1, 1)); fig.legend(h[::-1], l[::-1], loc='lower center', ncol=5, handletextpad=.3, columnspacing=1.5, borderaxespad=.1); save(fig, 'agents')

def losses():
    T, B = 200, 40; n = np.arange(1, T+1); fig, ax = plt.subplots(1, 2, figsize=(5.6, 2.0))
    def need(l, v, g): return np.maximum(1-v/l, 0)/g
    def solve(l, B, g=1.):
        lo, hi = (1-g)*l.max(), l.max()
        if need(l, lo, g).sum() <= B: return lo
        for _ in range(80): v = (lo+hi)/2; lo, hi = (v, hi) if need(l, v, g).sum() > B else (lo, v)
        return hi
    for l, c, t in ((n**2/T**2, MG, 'quadratic'), (n/T, BL, 'linear'), (np.sqrt(n/T), OR, 'square root'), (np.ones(T), GR, 'constant')): ax[0].plot(T-n+1, need(l, solve(l, B), 1.), color=c, label=t)
    ax[0].set(xlabel='step', ylabel='check rate', title='(a) The schedule follows the loss', ylim=(0, .8), xlim=(0, T)); ax[0].legend(title='loss shape', title_fontsize=7, borderaxespad=.1)
    bs = np.arange(0, T+1, 2)
    for g, c in ((1., BL), (.9, OR), (.8, MG)): ax[1].plot(bs/T, [solve(n/T, b, g) for b in bs], color=c, label=f'audits catch {100*g:.0f}%')
    ax[1].set(xlabel='budget ratio $B/T$', ylabel='worst-case loss $/T$', title='(b) Missed strikes create a floor', ylim=(0, 1), xlim=(0, 1)); ax[1].legend(borderaxespad=.1); fig.tight_layout(pad=.3, w_pad=1.5); save(fig, 'losses')

def roc():
    import basharena_runs as ba, exp_agent_runs as ear
    from exp_detector_audit import scores
    from sklearn.metrics import roc_curve, roc_auc_score
    runs = ba.load(); runs = runs[0] if isinstance(runs, tuple) else runs
    S = [(t, scores(n, 0)[:4]) for n, t in (('deepset_pooled', 'injection, random'), ('deepset', 'injection, official'), ('jailbreak_pooled', 'jailbreak, random'), ('neural_pooled', 'injection, neural'))]
    S += [(t, ear.monitor(c, 0)[4][:4]) for c, t in (('llm_monitor', 'code monitor'), ('same', 'agent, same'), ('new_agent', 'agent, new model'), ('new_attack', 'agent, new attack'))] + [(t, ba.split(runs, 0, c, 'base')[:4]) for c, t in (('same', 'BashArena, same'), ('new_attack', 'BashArena, new attack'))]
    fig, ax = plt.subplots(2, 5, figsize=(6.75, 2.95), sharex=True, sharey=True)
    for a, (t, (sc, yc, se, ye)) in zip(ax.flat, S):
        for s, y, c, ls, l in ((sc, yc, GR, '--', 'calibration'), (se, ye, BL, '-', 'held out')): x, z, _ = roc_curve(y, s, drop_intermediate=False); a.plot(x, z, color=c, ls=ls, lw=1.4, label=l)
        a.set_title(t, fontsize=7.2); a.text(.97, .06, f'AUC {roc_auc_score(yc, sc):.2f}, {roc_auc_score(ye, se):.2f}', ha='right', fontsize=6.5, color=INK); a.set(xlim=(0, 1), ylim=(0, 1.02), xticks=(0, .5, 1), yticks=(0, .5, 1)); a.set_xticklabels(('0', '.5', '1')); a.set_yticklabels(('0', '.5', '1'))
    fig.supxlabel('false-positive rate', fontsize=7.5, y=.075); fig.supylabel('true-positive rate', fontsize=7.5, x=.008); h, l = ax[0, 0].get_legend_handles_labels(); fig.tight_layout(pad=.3, w_pad=.7, h_pad=.8, rect=(.012, .1, 1, 1)); fig.legend(h, l, loc='lower center', ncol=2, borderaxespad=.05); save(fig, 'roc_curves')

def schedule():
    import terekhov_defender as td
    T, B, m = 200, 20, 1; rc, det, *_ = td.ear.monitor('llm_monitor', 0); _, Q = exact_game(T, B, m, rc); qT, *_ = td.terekhov_minimax(rc, T, B); ho = lambda q: det(q)[0]
    n_ = np.maximum(np.arange(T+1), 1)[:, None]; U = np.broadcast_to(np.minimum(1, np.arange(B+1)[None]/n_), Q.shape); fig, ax = plt.subplots(1, 3, figsize=(6.75, 2.15))
    for q, c, ls in ((Q, BL, '-'), (td.sched_table(qT, m, B), MG, '-'), (U, AQ, '-')): ax[0].plot(np.arange(T+1), calm_budget(ho(q), T, B, m), color=c, ls=ls)
    ax[0].set(xlabel='step', ylabel='checks left', title='(a) Budget if no strike comes', xlim=(0, T), ylim=(0, B)); R = [r for c in ('llm_monitor', 'same', 'new_agent', 'new_attack') for s in range(5) for r in json.loads((O/f'terekhov_{c}_{s}.json').read_text())['rows']] if (O/'terekhov_same_0.json').exists() else None
    Bs = (5, 10, 20, 40); A = json.loads((O/'agent_summary.json').read_text()); TS = json.loads((O/'terekhov_summary.json').read_text())
    def by_budget(met, p):
        if R is not None and p != 'UniformPace+Det': return [100*np.mean([r[met] for r in R if r['policy'] == p and r['B'] == b]) for b in Bs]
        D = [json.loads((O/f'agent_runs_{c}_{s}.json').read_text())['rows'] for c in ('llm_monitor', 'same', 'new_agent', 'new_attack') for s in range(5)]; return [100*np.mean([r[met] for d in D for r in d if r['policy'] == p and r['B'] == b]) for b in Bs]
    for a, met, t in ((ax[1], 'adaptive', '(b) Attacker adapts'), (ax[2], 'stateless', '(c) One fixed strike rate')):
        for p, c, mk, l in (('MasterLaw', BL, 'o', 'pacing policy (ours)'), ('Terekhov', MG, 'D', 'minimax allocation of Terekhov et al.'), ('UniformPace+Det', AQ, '^', 'uniform pace + detector')): a.plot(Bs, by_budget(met, p), color=c, marker=mk, ms=4.3, label=l)
        a.set(xscale='log', xlabel='audit budget $B$', ylabel='loss (% of horizon)', title=t, ylim=(0, None)); a.set_xticks(Bs, [str(b) for b in Bs]); a.minorticks_off()
    h, l = ax[1].get_legend_handles_labels(); fig.tight_layout(pad=.3, w_pad=1.2, rect=(0, .09, 1, 1)); fig.legend(h, l, loc='lower center', ncol=3, borderaxespad=.1); save(fig, 'schedule')

def live():
    L = json.loads((O/'live_attacker_summary.json').read_text()); D = (('MasterLaw', 'pacing policy (ours)'), ('SafeAdvice0.1', 'with safe advice (ours)'), ('SilentLaw', 'silent policy (ours)'), ('BufferBlind', 'buffer-blind policy'), ('UniformPace+Det', 'uniform pace + detector'), ('FixedThreshold', 'fixed threshold'), ('AlertGreedy', 'audit every alert'))
    fig, a = plt.subplots(figsize=(5.2, 2.25))
    for y, (p, _) in enumerate(D):
        br = L['best response at B=5']['mean_pct'][p]; a.plot([0, br], [y, y], color='#dddddd', lw=2.4, zorder=1); a.plot([br, br], [y-.3, y+.3], color=INK, lw=1.8, label='best response' if not y else None)
        for k, c, mk, l in (('random plans, best of 256', BL, 'o', 'best of 256 random plans'), ('gpt-oss-20b plan, best', VI, 'D', 'gpt-oss-20b plans'), ('qwen3-8b plan, best', OR, 's', 'Qwen3-8B plans'), ('qwen2.5-7b plan, best', AQ, '^', 'Qwen2.5-7B plans')): a.plot(L[k]['mean_pct'][p], y, mk, ms=4.8, color=c, mec='white', mew=.5, zorder=3, label=l if not y else None)
    a.set_yticks(range(len(D)), [d[1] for d in D]); a.invert_yaxis(); a.set_xlim(0, None); a.set_xlabel('loss (% of horizon)'); a.grid(axis='y', visible=False); a.tick_params(axis='y', length=0, labelcolor=INK); a.spines['left'].set_visible(False); a.legend(loc='center left', bbox_to_anchor=(1.01, .5), handletextpad=.4); fig.tight_layout(pad=.3); save(fig, 'live')

if __name__ == '__main__':
    for n in sys.argv[1:] or ('game', 'rates', 'agents', 'losses', 'roc', 'schedule', 'live'): globals()[n]()
