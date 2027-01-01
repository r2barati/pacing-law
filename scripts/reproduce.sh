#!/usr/bin/env bash
# Rebuild the experiments of the paper on a 4-core CPU.
#   reproduce.sh tables   tables, figures and quoted numbers from the archived results (about 1 minute)
#   reproduce.sh          also rerun every experiment of the main tables first (about 25 minutes)
#   reproduce.sh all      also rerun the longer appendix studies (about 45 minutes more)
# Results go to experiments/outputs/, tables and figures to results/. compare.py then checks them against the archive.
set -euo pipefail
WHAT=${1:-main}; case $WHAT in tables|main|all) ;; *) echo "usage: reproduce.sh [tables|all]"; exit 1;; esac
JOBS=$(env -u OMP_NUM_THREADS nproc); cd "$(dirname "$0")/../experiments"; export OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore
mkdir -p ../results/figures; [ -d outputs ] || tar xJf outputs.tar.xz
run() { xargs -P"$JOBS" -I{} sh -c "python3 {} > /dev/null && echo 'done: {}' || { echo 'FAILED: {}'; exit 1; }"; }
AGENTS="llm_monitor same new_agent new_attack"; ALL="deepset_pooled jailbreak_pooled neural_pooled $AGENTS"

if [ "$WHAT" != tables ]; then
  { for c in perfect_d1 perfect_d4 roc_d1 roc3_d3; do echo "verify_master_law.py $c"; done
    for c in none1 none4 alert roc3; do echo "verify_log_gap.py $c"; done
    for a in long "lp 1 none" "lp 2 none" "lp 1 alert" "lp 2 alert"; do echo "verify_silent_law.py $a"; done
    printf '%s\n' verify_reserve_rate.py verify_log_proof.py verify_escalation_cause.py verify_oblivious.py verify_constant_loss.py basharena_verify.py battery_check.py
    for a in uniform late; do echo "exp_frontier.py $a"; done; echo general_game.py verify
    for s in 0 1 2 3 4; do
      for n in deepset jailbreak deepset_pooled jailbreak_pooled neural_pooled; do echo "exp_detector_audit.py $n $s"; done
      for c in $AGENTS; do echo "exp_agent_runs.py $c $s"; echo "terekhov_defender.py run $c $s"; done
      for c in llm_monitor same new_agent; do echo "exp_general_agents.py $c $s"; done
      for c in same new_attack; do echo "basharena_runs.py $c $s"; done; done
    echo "exp_detector_audit.py neural 0"
    for a in "deepset 0 50" "deepset 50 100" "jailbreak 0 25" "jailbreak 25 50"; do echo "verify_certificate_coverage.py $a"; done
    for c in llm_monitor same; do for s in 0 1 2; do echo "live_attacker.py search $c $s"; done; done; } | run
  python3 terekhov_detector.py > /dev/null; python3 live_attacker.py eval > /dev/null
fi
if [ "$WHAT" = all ]; then
  { for a in fixed random condition; do echo "verify_escalation.py $a"; done; echo verify_forecasts.py; echo check_reduction.py
    for v in prep last3; do for s in 0 1 2 3 4; do for c in same new_attack; do echo "basharena_runs.py $c $s $v"; done; done; done
    for s in $(seq 0 24); do for n in $ALL; do echo "exp_policy_gap.py run $n $s"; done; done
    for s in $(seq 5 24); do for n in $ALL; do echo "exp_fresh_splits.py run $n $s"; done; for n in $AGENTS; do echo "exp_fresh_splits.py safe $n $s"; done; done; } | run
fi
for t in summarize_detector.py summarize_agent.py summarize_live.py "exp_general_agents.py summarize" "terekhov_defender.py summarize" basharena_summarize.py \
  "exp_fresh_splits.py summarize" "exp_policy_gap.py summarize" make_pacing_law_assets.py split_stats.py verify_consistency.py; do
  python3 $t > /dev/null          # no && here: set -e must stop the script if a step fails
  echo "done: $t"
done
printf 'make_extra_figures.py %s\n' game rates agents losses roc schedule live | run
python3 compare.py
