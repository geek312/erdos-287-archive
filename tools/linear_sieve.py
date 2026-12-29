"""Numerical reconstruction of the linear-sieve table. No prime-distribution input.
f and F below are the lower and upper sieve functions divided by exp(gamma).
This integrates the delay equations one unit at a time using dense output.
The values and root brackets are diagnostics in ordinary double precision.
"""
from math import log, floor
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

a, c = 1 / 9, 0.37
segments = {}

def scaled(s):
    """Return (s f(s), s F(s)) in the rescaled convention."""
    if s <= 2:
        return (0., 2.)
    j = min(8, floor(s))
    if j not in segments:
        j -= 1
    return segments[j](s)

def rhs(x, _):
    f, F = scaled(x - 1)
    return F / (x - 1), f / (x - 1)

for j in range(2, 9):
    sol = solve_ivp(rhs, (j, j + 1), scaled(j), method="DOP853",
                    dense_output=True, atol=1e-14, rtol=5e-14)
    if not sol.success:
        raise RuntimeError(sol.message)
    segments[j] = sol.sol

tri = quad(lambda t: log((1-t-c)/c)/(t*(1-t)), a, 1-2*c, epsabs=1e-13)[0]

def values(theta):
    lo = scaled(theta/a)[0] / theta
    cuts = [theta-j*a for j in range(2, 10) if a < theta-j*a < c]
    hi = quad(lambda t: scaled((theta-t)/a)[1] / (2*t*(theta-t)),
              a, c, points=cuts, epsabs=1e-12, epsrel=1e-12)[0]
    return (lo, hi, lo-hi, lo-hi-tri, lo-hi-4*tri)

if __name__ == "__main__":
    print("triple", tri, 4*tri)
    for th in [1/2,4/7,3/5,5/8,2/3,1]:
        print(f"{th:.7f}", *(f"{x:.8f}" for x in values(th)))
    for i in (3,4):
        root = brentq(lambda th: values(th)[i], a+c, 4/7)
        print("root",i,root)
