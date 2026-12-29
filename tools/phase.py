"""Reconstruct four illustrative rows, with no deletion filter. See docs/NUMERICS.md."""
import math


def trial(p, C):
    K = round(C * math.log(p))
    row = [n for n in range(1, K + 1, 2) if 3 * n > K]
    residues = [pow(n, -1, p) for n in row]
    covered = {0}
    for r in residues:
        covered |= {(u + r) % p for u in covered}
    minimum, arg = min(
        (sum(min((a*r) % p, (-a*r) % p)**2 for r in residues), a)
        for a in range(1, p)
    )
    norm = math.fsum(
        math.prod(abs(math.cos(math.pi * ((a*r) % p) / p)) for r in residues)
        for a in range(1, p)
    )
    print(p, C, K, row, minimum, arg, minimum / p**2, p-len(covered), norm)


for case in [(1009, 5), (1009, 8), (2003, 8), (3001, 8)]:
    trial(*case)
