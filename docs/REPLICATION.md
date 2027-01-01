# Replicate the paper

Everything runs on a CPU and needs no account, key or GPU. Use Python 3.12 or newer. The reported numbers come from Python 3.13 and the versions in `requirements.txt`.

```bash
pip install -r requirements.txt
```

| Goal | Command | Time on 4 cores |
|---|---|---|
| Tables, figures and quoted numbers from the archived results | `bash scripts/reproduce.sh tables` | 1 minute |
| The same after rerunning the main experiments | `bash scripts/reproduce.sh` | 25 minutes |
| The same with the longer appendix studies | `bash scripts/reproduce.sh all` | 70 minutes |
| The Lean proofs ([what is covered](../lean/README.md)) | `bash scripts/check_proofs.sh` | 3 minutes, 9 GB of disk |
| The language models as attackers | `bash scripts/rerun_live_attackers.sh qwen3-8b WORK_DIR` | hours, 6 to 16 GB of memory |
| The scores of the agent steps | `bash experiments/fetch_agent_data.sh WORK_DIR` | 8 minutes |

`reproduce.sh` unpacks the archived results into `experiments/outputs/` and writes tables and figures to `results/`. It stops if a number quoted in the paper no longer follows from the results. At the end `compare.py` checks every result file against the archive.

## From result to script

All scripts are in `experiments/`.

| Result | Script |
|---|---|
| Exact games against the law | `verify_master_law.py`, `verify_log_gap.py`, `verify_log_proof.py`, `verify_reserve_rate.py` |
| The equation for the exact game | `check_reduction.py` |
| Escalation of the exact policy | `verify_escalation.py`, `verify_escalation_cause.py` |
| Observability | `verify_oblivious.py` |
| Silent failures | `silent_law.py`, `verify_silent_law.py` |
| Constant loss | `verify_constant_loss.py` |
| Forecasts of the attack time | `exp_frontier.py`, `verify_forecasts.py` |
| Prompt-injection and jailbreak detectors | `exp_detector_audit.py`, `verify_certificate_coverage.py` |
| Agent runs and the code monitor | `exp_agent_runs.py`, `safe_advice.py` |
| The law used as a policy | `exp_policy_gap.py` |
| Twenty fresh splits and other ROC conventions | `exp_fresh_splits.py` |
| Variation across splits and quoted numbers | `split_stats.py` |
| Same policy, same loss in every study and in the package | `verify_consistency.py` |
| The fixed schedule of Terekhov et al. | `terekhov_defender.py`, `terekhov_detector.py` |
| BashArena | `basharena_runs.py`, `basharena_summarize.py`, `basharena_verify.py` |
| Language models as attackers | `live_attacker.py`, `summarize_live.py` |
| Audits that miss and other losses | `general_game.py`, `exp_general_agents.py` |
| The caution about simulators | `battery_check.py` |
| Figures | `make_pacing_law_assets.py`, `make_extra_figures.py` |

Sources and licences of the data are in [`experiments/data/README.md`](../experiments/data/README.md).
