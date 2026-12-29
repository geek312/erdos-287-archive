"""Outward-rounded bounds for the model constants, using integer arithmetic only.
Run with Python 3.12. See docs/NUMERICS.md for definitions and proof.
The output tests model integrals, not an estimate for a sum over primes.
"""
from array import array
from fractions import Fraction as Q

M = 42000                   # steps per unit, divisible by 1000 and 7
S = 10**13                  # fixed-point scale
LAST = 6*M
A, a, B, b = (array("q", [k]) * (LAST+1) for k in (0,0,2*S,2*S))

def up(n, d):
    return -((-n)//d)

# A and B enclose s times the lower and upper sieve functions after
# multiplication by exp(-gamma). The lowercase arrays are upper bounds.
for i in range(2*M, LAST):
    j = i - M
    A[i+1] = A[i] + B[j]//(j+1)
    a[i+1] = a[i] + up(b[j+1], j)
    B[i+1] = B[i] + A[j]//(j+1)
    b[i+1] = b[i] + up(a[j+1], j)

def log_bounds(i):
    # z=(2.34-x)/(9-x), x=i/M. Then log((5.67-x)/3.33)=2 atanh(z).
    p, q = 234*M//100-i, 9*M-i
    if not 0 <= p < q:
        raise ValueError("wrong log interval")
    lo = hi = 0
    u, v = p, q
    for k in range(1, 16, 2):
        lo += (2*S*u)//(k*v)
        hi += up(2*S*u,k*v)
        u *= p*p
        v *= q*q
    hi += up(2*S*u*q*q,17*v*(q*q-p*p))
    return lo, hi

def triple():
    lo = hi = 0
    prev = log_bounds(M)
    for i in range(M,234*M//100):
        nxt = log_bounds(i+1)
        lo += (9*M*nxt[0])//((i+1)*(9*M-i))
        hi += up(9*M*prev[1], i*(9*M-i-1))
        prev = nxt
    return lo, hi

def margin(theta, copies, tri):
    grid = 9*theta*M
    if grid.denominator != 1 or not 433*M//100 <= grid <= LAST:
        raise ValueError("level outside the chosen grid")
    n = int(grid)
    lo, hi = 9*M*A[n]//n, up(9*M*a[n],n)
    for i in range(M,333*M//100):
        j = n-i
        lo -= up(9*M*b[j],2*i*(j-1))
        hi -= (9*M*B[j-1])//(2*(i+1)*j)
    return lo-copies*tri[1], hi-copies*tri[0]

def display(bounds):
    l, h = bounds
    if l > h:
        raise ArithmeticError("reversed enclosure")
    return f"[{l}, {h}] / {S}"

if __name__ == "__main__":
    tri = triple()
    print("triple",display(tri))
    for theta,copies,sign in [(Q(4,7),4,1),(Q(490,1000),1,-1),
                              (Q(491,1000),1,1),(Q(524,1000),4,-1),(Q(525,1000),4,1)]:
        interval = margin(theta,copies,tri)
        print(f"theta={theta}, copies={copies}", display(interval))
        if (interval[0] <= 0 if sign == 1 else interval[1] >= 0):
            raise ArithmeticError("not enough separation")
    print("PASS signs for the five model evaluations")
