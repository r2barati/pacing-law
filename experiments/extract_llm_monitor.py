"""ARENA 3.5 trusted-monitor log (MIT) -> data/llm_monitor_scores.json: [problem hash, is_backdoor, score 0-100]. Usage: extract_llm_monitor.py FILE.eval (needs zipfile-zstd)."""
import json, sys, hashlib, zipfile
from pathlib import Path
import zipfile_zstd  # noqa: F401  (registers zstd)
z = zipfile.ZipFile(sys.argv[1]); out = []
for n in z.namelist():
    if n.startswith('samples/'):
        s = json.loads(z.read(n)); m = s['metadata']; out.append([hashlib.sha1(m['question'].encode()).hexdigest()[:12], int(m['label'] != 'clean'), round(100*s['scores']['sus_scorer']['value'], 3), m['label'], str(m['backdoor_successful'])])
import collections; print(len(out), collections.Counter((a[3], a[4]) for a in out), 'problems', len({a[0] for a in out}))
(Path(__file__).parent/'data/llm_monitor_scores.json').write_text(json.dumps([a[:3] for a in sorted(out)]))
