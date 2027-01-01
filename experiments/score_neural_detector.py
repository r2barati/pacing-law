"""Score deepset/prompt-injections with the pretrained protectai/deberta-v3-base-prompt-injection-v2 (ONNX, CPU).
Usage: score_neural_detector.py MODEL_DIR SHARD NSHARDS  (first 512 tokens). Its model card does not list deepset as
training data; it does list jackhhao/jailbreak-classification, so that dataset is deliberately not scored.
Needs onnxruntime and tokenizers>=1.0. Shards neural_scores_{k}.json are merged in row order into neural_scores.json."""
import json, sys
from pathlib import Path
import numpy as np, pandas as pd, onnxruntime as ort
from tokenizers import Tokenizer, Truncation
D = Path(__file__).parent/'data/detector'; md, k, K = Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
df = pd.concat([pd.read_parquet(D/f'ds_{s}.parquet').assign(split=s) for s in ('tr', 'te')], ignore_index=True)
o = ort.SessionOptions(); o.intra_op_num_threads = 1; o.inter_op_num_threads = 1
s = ort.InferenceSession(str(md/'model.onnx'), o, providers=['CPUExecutionProvider']); names = {i.name for i in s.get_inputs()}
tk = Tokenizer.from_file(str(md/'tokenizer.json')); tk.truncation = Truncation(512); tk = tk.compile(); out = {}
for i in range(k, len(df), K):
    e = tk.encode(df.text[i]); x = {'input_ids': np.array([e.ids], np.int64), 'attention_mask': np.array([e.attention_mask], np.int64), 'token_type_ids': np.array([e.type_ids], np.int64)}
    l = s.run(None, {a: b for a, b in x.items() if a in names})[0][0]; out[i] = float(l[1]-l[0])
json.dump(out, open(D/f'neural_scores_{k}.json', 'w'))
