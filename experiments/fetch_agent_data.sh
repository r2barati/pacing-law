#!/usr/bin/env bash
# Rebuild data/agent_steps_scores.json and data/llm_monitor_scores.json from the public MIT-licensed sources (about 8 minutes on 4 cores).
# Only needed to regenerate the archived scores. Needs onnxruntime, tokenizers>=1.0, zipfile-zstd. Usage: fetch_agent_data.sh WORK_DIR
set -euo pipefail; cd "$(dirname "$0")"; W=$(realpath -m "$1"); mkdir -p "$W/adj" "$W/model" "$W/out"; H=https://huggingface.co
for f in qwen2.5-7b qwen2.5-14b qwen2.5-7b-multistep; do curl -sSfL -o "$W/adj/$f.jsonl" $H/datasets/ArsalanKaleem/agentdojo-steps/resolve/main/data/$f.jsonl; done
curl -sSfL -o "$W/monitor.eval" $H/datasets/arena-education/3.5-ai-control-trusted-logs/resolve/main/logs/detect-backdoor-task_rechecked_v2.eval
for f in model.onnx tokenizer.json; do curl -sSfL -o "$W/model/$f" $H/protectai/deberta-v3-base-prompt-injection-v2/resolve/main/onnx/$f; done
python3 extract_llm_monitor.py "$W/monitor.eval"
seq 0 3 | xargs -P4 -I{} python3 score_agent_steps.py "$W/adj" "$W/model" {} 4 "$W/out"; python3 score_agent_steps.py "$W/adj" merge "$W/out"
