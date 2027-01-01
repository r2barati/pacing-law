"""Compare experiments/outputs/ with the archived results in outputs.tar.xz. Numbers may differ by rounding only."""
import json, sys, tarfile
from pathlib import Path

H = Path(__file__).parent


def worst(a, b):
    """Largest difference between two JSON values (infinite if their shape or text differs)."""
    if isinstance(a, dict) and isinstance(b, dict) and a.keys() == b.keys(): return max((worst(a[k], b[k]) for k in a), default=0.)
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b): return max((worst(x, y) for x, y in zip(a, b)), default=0.)
    if a == b or (a != a and b != b): return 0.
    num = (int, float); return abs(a-b)/max(1., abs(a)) if isinstance(a, num) and isinstance(b, num) else float('inf')


bad = []; n = 0
with tarfile.open(H/'outputs.tar.xz') as t:
    for m in t:
        if not m.isfile(): continue
        n += 1; f = H/m.name
        d = worst(json.load(t.extractfile(m)), json.loads(f.read_text())) if f.exists() else float('inf')
        if d > 1e-6: bad.append(f'{m.name}: {d:.2g}')
print(*bad, sep='\n')
if bad: sys.exit(f'{len(bad)} of {n} result files differ from the archive')
print(f'OK: all {n} result files agree with the archive')
