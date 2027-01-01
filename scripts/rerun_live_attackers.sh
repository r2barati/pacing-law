#!/usr/bin/env bash
# OPTIONAL: ask the language models of Section "Live attackers" again. reproduce.sh does not need this: it reads their archived answers.
# Free: open weights (Apache-2.0), no account, no key, no GPU. Works on a copy, so the archived answers are never overwritten. An interrupted run continues where it stopped.
# Usage: rerun_live_attackers.sh qwen2.5-7b|qwen3-8b|gpt-oss-20b WORK_DIR        Needs: pip install llama-cpp-python==0.3.38
#   memory and disk: 6 GB, 6 GB, 16 GB (gpt-oss-20b file: 12 GB). Sampled plans can differ in detail between processors; the step-by-step probabilities should agree closely.
set -euo pipefail; N=$1; W=$(realpath -m "$2"); R=$(cd "$(dirname "$0")/.." && pwd); H=https://huggingface.co; mkdir -p "$W/models" "$W/results"
case $N in
  qwen2.5-7b) U=$H/Qwen/Qwen2.5-7B-Instruct-GGUF/resolve/bb5d59e06d9551d752d08b292a50eb208b07ab1f
    F="qwen2.5-7b-instruct-q4_0-00001-of-00002.gguf:09cda9ec3aff8b5d3a760ddd16d26351e2dbf01f5c4ad4d05e18ac666708a6a2 qwen2.5-7b-instruct-q4_0-00002-of-00002.gguf:db92b5c30da42fbfa33af1c501f4be6fcba1c85348d879d794b475154c0fe564";;
  qwen3-8b) U=$H/Qwen/Qwen3-8B-GGUF/resolve/7c41481f57cb95916b40956ab2f0b139b296d974; F=Qwen3-8B-Q4_K_M.gguf:d98cdcbd03e17ce47681435b5150e34c1417f50b5c0019dd560e4882c5745785;;
  gpt-oss-20b) U=$H/ggml-org/gpt-oss-20b-GGUF/resolve/41e8a94d15d62070b36cf4553a0250717ecf46b8; F=gpt-oss-20b-MXFP4.gguf:27cd6c432c7672cb812a92f611cf3ba7bbc35928262bb1e1253ff4ee6ae35901;;
  *) echo "unknown model $N"; exit 1;; esac
for f in $F; do p=$W/models/${f%%:*}; [ -f "$p" ] || { curl -fL --retry 5 -C - -o "$p.part" "$U/${f%%:*}"; mv "$p.part" "$p"; }; echo "${f##*:}  $p" | sha256sum -c -; done
[ -d "$W/experiments" ] || { cp -r "$R/experiments" "$W/experiments"; [ -d "$W/experiments/outputs" ] || tar xJf "$R/experiments/outputs.tar.xz" -C "$W/experiments"; }
D=$W/experiments/data; [ -f "$W/started_$N" ] || { rm -f "$D/live_attacker_$N.json" "$D/live_attacker_$N.partial" "$D/live_attacker_plans_$N.jsonl"; touch "$W/started_$N"; }     # deletes only in the copy
G=$W/models/$(echo $F | cut -d' ' -f1 | cut -d: -f1); cd "$W/experiments"; T=$(nproc)
[ -f "$D/live_attacker_$N.json" ] || python3 live_attacker.py surface "$N" "$G" "$T"
python3 live_attacker.py plan "$N" "$G" "$T"; python3 live_attacker.py eval; python3 summarize_live.py
echo "new answers: $D   new summary: $W/experiments/outputs/live_attacker_summary.json   archived: live_attacker_summary.json in $R/experiments/outputs.tar.xz"
