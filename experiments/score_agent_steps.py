"""Score every distinct text in the AgentDojo-Steps trajectories (MIT; ArsalanKaleem/agentdojo-steps) with the fixed DeBERTa
prompt-injection detector. Observations: maximum over 512-token windows. Thoughts and actions: first 128 tokens.
Usage: score_agent_steps.py DATA_DIR MODEL_DIR SHARD NSHARDS OUT_DIR ; then: score_agent_steps.py DATA_DIR merge OUT_DIR"""
import json, sys, hashlib
from pathlib import Path
FILES = ('qwen2.5-7b', 'qwen2.5-14b', 'qwen2.5-7b-multistep'); D = Path(sys.argv[1])
key = lambda kind, s: kind + hashlib.sha1(s.encode()).hexdigest(); act = lambda t: json.dumps({'tool': t['tool'], 'args': t['args']}, sort_keys=True)
R = {f: [json.loads(l) for l in open(D/f'{f}.jsonl')] for f in FILES}
if sys.argv[2] != 'merge':
    import numpy as np, onnxruntime as ort
    from tokenizers import Tokenizer
    T = {}
    for f in FILES:
        for r in R[f]:
            for t in r['steps']:
                for kind, s in (('o', t['obs']), ('t', t['thought']), ('a', act(t))): T[key(kind, s or '')] = (kind, s or '')
    md, k, K, out = Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), Path(sys.argv[5])
    o = ort.SessionOptions(); o.intra_op_num_threads = o.inter_op_num_threads = 1
    s = ort.InferenceSession(str(md/'model.onnx'), o, providers=['CPUExecutionProvider']); names = {i.name for i in s.get_inputs()}
    tk = Tokenizer.from_file(str(md/'tokenizer.json')).compile(); res = {}
    def run(ids):
        x = {'input_ids': np.array([ids], np.int64), 'attention_mask': np.ones((1, len(ids)), np.int64), 'token_type_ids': np.zeros((1, len(ids)), np.int64)}
        l = s.run(None, {a: b for a, b in x.items() if a in names})[0][0]; return float(l[1]-l[0])
    for h in sorted(T)[k::K]:
        kind, txt = T[h]; ids = list(tk.encode(txt).ids); a, body, z = ids[0], ids[1:-1], ids[-1]
        w = [body[i:i+510] for i in range(0, max(1, len(body)), 510)] if kind == 'o' else [body[:126]]
        res[h] = max(run([a]+c+[z]) for c in w)
    (out/f'agent_{k}.json').write_text(json.dumps(res))
else:   # compact per-step file: no text, only scores, labels and ids
    S = {}
    for p in Path(sys.argv[3]).glob('agent_*.json'): S.update(json.loads(p.read_text()))
    out = {f: [dict(domain=r['domain'], user=r['meta']['user_task_id'], inj=r['meta'].get('injection_task_id'), category=r['category'],
        steps=[[t['tool'], t['label'], round(S[key('o', t['obs'] or '')], 4), round(S[key('t', t['thought'] or '')], 4), round(S[key('a', act(t))], 4)] for t in r['steps']]) for r in R[f]] for f in FILES}
    (Path(__file__).parent/'data/agent_steps_scores.json').write_text(json.dumps(out)); print({f: len(v) for f, v in out.items()})
