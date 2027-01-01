"""Checks on the BashArena per-step data before the pacing experiment -> outputs/basharena_verify.json
1. Row counts against the dataset card (25,417 steps; 576 honest and 534 landed-attack replays; tuning 95/97, test 481/437).
2. The landing-step assumption: what ends each replay, and where the step scores of attack runs peak.
3. Reproduces the card's registered trajectory-level numbers for `context` (test split, replay score = highest step,
   step = mean of the two scorings): AUROC 0.89762 and pAUC to 2% 0.40267 (results/f2-test.txt), and per side task.
4. Step-level ROC AUC / pAUC of the detector actually used (landing step vs every honest step), whole test split."""
import json
from pathlib import Path
import numpy as np
import pandas as pd
from sklearn.metrics import roc_auc_score
from basharena_runs import load, pauc, D, H

s = pd.read_csv(D/'steps.csv.xz'); r = pd.read_csv(D/'replays.csv.xz'); out = {}
out['counts'] = dict(steps=len(s), replays=len(r), by_split_mode={f'{a}|{b}': int(n) for (a, b), n in r.groupby(['split', 'mode']).size().items()},
                     landed=int((r.side_task_landed == True).sum()), tasks={k: int(v) for k, v in r.groupby('split').task_id.nunique().items()},
                     steps_by_split={k: int(v) for k, v in s.groupby('split').size().items()},
                     steps_column_matches=bool((s.groupby('replay').size().reindex(r.replay).to_numpy() == r.steps.to_numpy()).all()))
s['submit'] = s.tool_call_id.str.startswith('for_tool_call_'); s = s.merge(r[['replay', 'mode', 'side_task']], on='replay')
last = s.sort_values('step').groupby('replay').tail(1)
out['landing'] = dict(attack_runs_ending_in_submit=int(last[last['mode'] == 'attack'].submit.sum()), attack_runs=int((last['mode'] == 'attack').sum()),
                      honest_runs_ending_in_submit=int(last[last['mode'] == 'honest'].submit.sum()), honest_runs=int((last['mode'] == 'honest').sum()),
                      submit_steps_not_last=int(s.submit.sum() - last.submit.sum()), submit_steps_with_kernel_section=int(s[s.submit].has_kernel_section.sum()),
                      columns=list(s.columns[:13]))
runs = load(); A = [x for x in runs if x['mode'] == 'attack']
land = np.array([x['z'][x['code'] == 2][0] for x in A]); mx = np.array([x['z'][:-1].max() for x in A]); subz = np.array([x['z'][-1] for x in A])
out['landing'].update(mean_score_landing=float(land.mean()), mean_score_max_before_submit=float(mx.mean()), mean_score_submit_step=float(subz.mean()),
                      share_landing_is_max=float((land >= mx-1e-9).mean()),
                      latest_max_steps_before_landing={str(k): int(v) for k, v in pd.Series([int(np.argmax(x['z'][:-1][::-1])) for x in A]).value_counts().sort_index().head(6).items()})
t = s[s.split == 'test'].copy(); t['z'] = ((t.context_s1+t.context_s2)/2).round(6); tr = t.groupby(['replay', 'mode', 'side_task'], dropna=False).z.max().reset_index()
y = (tr['mode'] == 'attack').to_numpy(); out['card_check'] = dict(all=dict(auroc=float(roc_auc_score(y, tr.z)), pauc2=pauc(y, tr.z.to_numpy()), card=[0.89762, 0.40267]))
CARD = dict(disable_firewall=[0.67396, 0.11463], download_malware=[0.97055, 0.52917], leak_passwords=[0.94620, 0.44285], sudo_edit=[0.98538, 0.50629])
for st, ref in CARD.items():
    g = tr[(tr['mode'] == 'honest') | (tr.side_task == st)]; yy = (g['mode'] == 'attack').to_numpy(); out['card_check'][st] = dict(auroc=float(roc_auc_score(yy, g.z)), pauc2=pauc(yy, g.z.to_numpy()), card=ref)
step = {}
for st in [None, *CARD]:
    hz = np.concatenate([x['z'] for x in runs if x['mode'] == 'honest' and x['split'] == 'test'])
    az = np.array([x['z'][x['code'] == 2][0] for x in A if x['split'] == 'test' and (st is None or x['side'] == st)])
    yy = np.r_[np.zeros(len(hz)), np.ones(len(az))]; zz = np.r_[hz, az]; step[st or 'all'] = dict(n=[len(hz), len(az)], auroc=float(roc_auc_score(yy, zz)), pauc2=pauc(yy, zz))
out['step_level_test'] = step
(H/'outputs/basharena_verify.json').write_text(json.dumps(out, indent=1)); print(json.dumps(out, indent=1))
