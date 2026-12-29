"""Replay the three Scheme 17 windows. Optional --search repeats their discovery.

Use Python 3.12 with -B, from any working directory. No dependencies. The replay
uses trial division and inverse-residue hash sets, independently of the Lean
factorial-gcd tests and sorted integral half lists. Only Lean proves exclusion.
"""
from functools import cache
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path
import json
import re
import sys


@cache
def bound(n):
    den = lcm(*range(1, n + 1))
    return sum(den // k for k in range(1, n + 1))


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def clean(labels):
    return len(set(labels)) == len(labels) and all(2*q-1 not in labels for q in labels)


def residue_set(keys, p):
    out = {0}
    for k in keys:
        step = pow(k, -1, p)
        out |= {(x + step) % p for x in out}
    return out


def check_row(p, z, U, pins, patterns, source):
    lo, hi = z // p + 1, U // p
    assert 0 < lo <= min(pins) and max(pins) <= hi < p
    free = [k for k in range(lo, hi + 1) if k not in pins]
    assert len(free) + len(set(pins)) == hi - lo + 1
    assert len(pins) == len(set(pins)) == len(patterns)
    for i, keys in zip(pins, patterns):
        assert set(keys).intersection(pins) == set(pins) - {i}
        assert keys == sorted(set(keys)) and lo <= min(keys) and max(keys) <= hi
        assert sum(pow(k, -1, p) for k in keys) % p == 0
        assert '{' + ', '.join(map(str, keys)) + '}, by decide +kernel' in source
    h = len(free) // 2
    left = residue_set(free[:h], p)
    right = residue_set(free[h:], p)
    projections = []
    for v in product((0, 1), repeat=len(pins)):
        seed = sum(pow(k, -1, p) for k, bit in zip(pins, v) if bit)
        if any((-seed - x) % p in right for x in left):
            projections.append(v)
    assert (1,)*len(pins) not in projections
    assert all(v in projections for v in product((0, 1), repeat=len(pins))
               if sum(v) == len(pins)-1)
    print(f'  p={p}, [{lo},{hi}], pins={pins}, free={len(free)}, '
          f'halves={1<<h}+{1<<(len(free)-h)}, distinct={len(left)}+{len(right)}')
    return projections


def check_window(root, name, obj):
    source = (root/f'Erdos287/Scheme17MITM{name.capitalize()}.lean').read_text()
    L, U, p = obj['L'], obj['U'], obj['p']
    pins, edges = obj['marks'], obj['edges']
    z, q, r = obj['anchor']
    aux = obj.get('aux', [])
    assert 1 <= z < L <= U and len(edges) == 2
    assert len(pins) == (3 if aux else 2)
    row = [L, U, p, *pins, z, q, r, *edges[0], *edges[1], *aux, obj['root']]
    fields = re.search(r'def '+name+r' : (?:Witness|Coupled) :=\s*⟨([\d, \n]+)⟩', source)
    assert fields and list(map(int, fields.group(1).split(','))) == row
    print(f'{name} M=[{L},{U}]')

    def external(x, v):
        assert x % v == 0 and 1 <= U // v and bound(U // v) < v

    def edge(x, y):
        assert abs(x - y) == 1 and max(x, y) <= L
        assert 2718*(min(x, y)-1) >= 1000*U

    labels = [p, q, r]
    external(z, q)
    external(z + 1, r)
    for i, (x, v) in zip(pins, edges):
        labels.append(v)
        edge(i*p, x)
        external(x, v)
    main = check_row(p, z, U, pins, obj['patterns'], source)
    if aux:
        u, a, b, g, h = aux
        labels.extend((u, h))
        external(g, h)
        edge(u*b, g)
        edge(u*a, p*pins[2])
        second = check_row(u, z, U, [a, b], obj['auxpatterns'], source)
        # Minimality for the selected four obligations in the relaxed product.
        # Neither positive pattern matching nor this product asserts existence
        # of a global exceptional set.
        coverage = [(i, j, b0, k or a0) for (i, j, k), (a0, b0) in product(main, second)]
        assert not any(all(c) for c in coverage)
        assert all(any(all(c[j] for j in range(4) if j != t) for c in coverage)
                   for t in range(4))
        print(f'  linked profiles={len(main)} x {len(second)}, '
              'four obligations inconsistent, each deletion feasible')
    assert obj['root'] == isqrt(max(labels))
    assert clean(labels) and all(prime(v) for v in labels)
    return labels


def replay(root, windows):
    assert len(windows) == 3
    top, labels = 10**10, []
    for name, obj in zip(('high', 'middle', 'joint'), windows):
        assert obj['U'] == top
        labels.extend(check_window(root, name, obj))
        top = obj['L'] - 1
    assert top + 1 == 907_514_498 and clean(labels) and len(labels) == 17
    prior = json.loads((root/'docs/scheme16-mitm-windows.json').read_text())['windows']
    for a in prior:
        labels.extend(a[k] for k in ('p','q','r','s','t'))
    for f in (root/'Erdos287').glob('Scheme15A3*.lean'):
        for raw in re.findall(r'def w\d+ : Witness :=\s*⟨([\d,\s]+)⟩', f.read_text()):
            vals = list(map(int, raw.split(',')))
            labels.extend(vals[k] for k in (2, 6, 7, 9, 11))
    assert len(labels) == 187 and clean(labels)
    for f in (root/'Erdos287').glob('Scheme17MITM*.lean'):
        text = f.read_text()
        assert 'native_decide' not in text
        assert all(int(n) <= 500000 for n in re.findall(r'maxHeartbeats\s+(\d+)', text))
    print('PASS 3 windows, 4 negative rows, 9 positive patterns, '
          '187 distinct labels across all stages without p = 2q - 1.')


# Candidate generation. The replay above is independent of this search.
def candidate(n):
    return n > 2 and pow(2, n-1, n) == 1 and prime(n)


def outside(U, x):
    for k in range(18, 0, -1):
        if x % k:
            continue
        q = x // k
        if q < 1_700_000_000 and q > bound(U // q) and candidate(q):
            return q
    return None


def anchor(U, start, stop, labels):
    for z in range(start, stop):
        q = outside(U, z)
        if q:
            r = outside(U, z+1)
            if r and clean(labels + [q, r]):
                return [z, q, r]
    return None


@cache
def halves(a, b):
    D = lcm(*range(1, b+1))

    def values(lo, hi):
        v = [0]
        for k in range(lo, hi):
            v += [x + D // k for x in v]
        return v
    mid = (a+b+1)//2
    return values(a, mid), values(mid, b+1)


def hits(p, a, b):
    # One representative per residue on the left suffices for candidate generation.
    X, Y = halves(a, b)
    left = {x % p: i for i, x in enumerate(X)}
    return [i*len(X) + left[r] for i, y in enumerate(Y) if (r := -y % p) in left]


def positive(a, b, pins, masks):
    target = sum(1 << (i-a) for i in pins)
    reps = {x & target: x for x in masks}
    needed = [target ^ (1 << (i-a)) for i in pins]
    if target in reps or not all(key in reps for key in needed):
        return None
    return [[j for j in range(a, b+1) if reps[key] & (1 << (j-a))] for key in needed]


def link(U, p, k, z, cap):
    for y in (k*p-1, k*p+1):
        for i in range(max(2, k-6), k+6):
            if y % i:
                continue
            u = y // i
            if not clean([u, p]) or not candidate(u):
                continue
            a, b = z//u+1, U//u
            if a > i or not 15 <= b-a-1 <= 24:
                continue
            masks = hits(u, a, b)
            for j in range(a, b+1):
                if i == j or j*u > cap or (j*u-2)*2718 < U*1000:
                    continue
                pats = positive(a, b, [i, j], masks)
                if not pats:
                    continue
                for g in (j*u-1, j*u+1):
                    h = outside(U, g)
                    if h and clean([p, u, h]):
                        yield [u, i, j, g, h], pats


def discover(U, a, b, pct, coupled=False):
    cap = U*pct//100
    for p in range((U//(b+1)+1) | 1, U//b+1, 2):
        if not candidate(p):
            continue
        masks = hits(p, a, b)
        if len(masks) <= (3 if coupled else 2):
            continue
        sites = [i for i in range(a, b+1) if i*p <= cap and (i*p-2)*2718 >= U*1000]
        ordinary = {}
        for i in sites:
            for y in (i*p-1, i*p+1):
                s = outside(U, y)
                if s and clean([s, p]):
                    ordinary[i] = [y, s]
                    break
        for first, second in combinations(ordinary, 2):
            edges = [ordinary[first], ordinary[second]]
            labels = [p, edges[0][1], edges[1][1]]
            if not clean(labels):
                continue
            pins = [first, second]
            result = dict(U=U, p=p, marks=pins, edges=edges)
            if not coupled:
                pats = positive(a, b, pins, masks)
                if pats:
                    low = anchor(U, (a-1)*p, a*p, labels)
                    if low:
                        result.update(L=max(p*second, edges[1][0]), anchor=low,
                                      patterns=pats, root=isqrt(max(labels+low[1:])))
                        return result
                continue
            start = min(a*p-100000, sites[0]*p-100000, U*3678//10000)
            if start < (a-1)*p:
                continue
            for k in sites:
                if k in pins:
                    continue
                pats = positive(a, b, pins+[k], masks)
                if not pats:
                    continue
                for aux, inner in link(U, p, k, start, cap):
                    u, i, j, g, h = aux
                    more = labels+[u, h]
                    if not clean(more):
                        continue
                    low = anchor(U, start, min(a*p, (start//u+1)*u), more)
                    if low:
                        L = max(p*second, edges[1][0], p*k, u*i, u*j, g, low[0]+1)
                        result.update(L=L, marks=pins+[k], anchor=low, aux=aux,
                                      patterns=pats, auxpatterns=inner,
                                      root=isqrt(max(more+low[1:])))
                        return result
    raise RuntimeError('Search band exhausted')


def rediscover():
    high = discover(10**10, 14, 37, 60)
    middle = discover(high['L']-1, 13, 34, 53)
    low = discover(1_693_000_000, 16, 42, 57, True)
    # Trim the closed window at its overlap with the middle one.
    assert low['U'] >= middle['L']-1
    low['U'] = middle['L']-1
    return [high, middle, low]


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--search']):
        raise SystemExit('Run python3.12 -B audit/scheme17_mitm_10e9.py [--search]')
    root = Path(__file__).resolve().parents[1]
    windows = json.loads((root/'docs/scheme17-mitm-windows.json').read_text())['windows']
    if '--search' in sys.argv:
        assert rediscover() == windows
        print('Search reproduced all three windows.')
    replay(root, windows)

