"""Audit the eight A3 windows, independently of the Lean half-row algorithm.

Run with Python 3.12 and -B. Each positive pattern is a cofactor solution
at the upper endpoint only. The negative two-mark test applies throughout.
"""
import json
from math import isqrt, lcm
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
windows = json.loads((root / 'docs/scheme16-mitm-windows.json').read_text())['windows']
files = sorted((root / 'Erdos287').glob('Scheme16MITM*.lean'))
source = '\n'.join(f.read_text() for f in files)
certs = re.findall(r'def (v\d\d) : Witness :=\s*⟨([\d ,]+)⟩', source)
assert len(certs) == len(dict(certs)) == len(windows) == 8
assert not re.search(r'native_decide|maxHeartbeats (?!400000\b)', source)


def show(items):
    return ', '.join(map(str, items))


def residues(keys, p):
    """Use modular inverses and hash sets, independently of sorted merging."""
    sums = {0}
    for k in keys:
        d = pow(k, -1, p)
        sums |= {(a + d) % p for a in sums}
    return sums


prev = top = 1_000_000_001
ceiling = top
maximum = 0
for k, obj in enumerate(windows):
    name = f'v{k:02d}'
    assert obj['name'] == name
    fields = [obj[field] for field in 'L U p i j z q r y s w t root'.split()]
    L, U, p, i, j, z, q, r, y, s, w, t, B = fields
    x1, x2 = obj['mark_i'], obj['mark_j']
    assert show(fields) == dict(certs)[name]
    assert f'theorem {name}_verified : Verified {name} := by decide +kernel' in source
    pattern = (f'theorem {name}_genuine : Genuine {name} :=\n'
               f'  ⟨{name}_verified.1, ⟨{{{show(x1)}}}, by decide +kernel⟩,\n'
               f'   ⟨{{{show(x2)}}}, by decide +kernel⟩⟩')
    assert pattern in source
    assert z + 1 <= L <= prev - 1 <= U < ceiling
    prev, ceiling = L, U
    labels = [p, q, r, s, t]
    assert len(set(labels)) == 5 and B == isqrt(max(labels))
    for a in labels:
        assert a > 1 and all(a % d for d in range(2, isqrt(a) + 1))
        assert all(a != 2 * b - 1 for b in labels)
    for point, a in [(z, q), (z + 1, r), (y, s), (w, t)]:
        assert point % a == 0 and U >= a
        row = range(1, U // a + 1)
        D = lcm(*row)
        assert a > sum(D // k for k in row)
    for site, outside in [(p * i, y), (p * j, w)]:
        assert abs(site - outside) == 1 and max(site, outside) <= L
        assert 2718 * (min(site, outside) - 1) >= 1000 * U

    lo, hi = z // p + 1, U // p
    assert 1 <= lo <= i < j <= hi < p
    for pin, other, keys in [(i, j, x1), (j, i, x2)]:
        assert len(set(keys)) == len(keys)
        assert pin in keys and other not in keys
        assert lo <= min(keys) and max(keys) <= hi
        assert sum(pow(a, -1, p) for a in keys) % p == 0

    # Both marks are forced. A solution would require matching half sums.
    free = [a for a in range(lo, hi + 1) if a not in (i, j)]
    m = len(free)
    split = m // 2
    assert m == hi - lo - 1 <= 24
    maximum = max(maximum, m)
    left, right = residues(free[:split], p), residues(free[split:], p)
    seed = pow(i, -1, p) + pow(j, -1, p)
    assert all((-a - seed) % p not in right for a in left)
    print(f'{name} [{L},{U}] p={p} m={m} '
          f'entries={2**split}+{2**(m-split)} distinct={len(left)}+{len(right)}')

assert maximum == 19 and prev == 25_129_285 <= 50_000_001
print(f'PASS 8 windows, 40 prime occurrences, 16 individual patterns, '
      f'{top-prev} distinct maxima in [{prev},{top-1}].')
