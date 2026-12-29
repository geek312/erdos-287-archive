"""Check the final paper's tables and unfiltered phase rows against recomputed numbers.

Usage, from the companion root with dependencies installed
    python3.12 -B tools/check_manuscript.py /path/to/your-paper.tex
The TeX is read as text, without executing it.
"""
from decimal import Decimal as D, ROUND_HALF_UP, getcontext
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Re-enable Python assertions.")
if len(sys.argv) != 2:
    raise SystemExit("Pass the path of the manuscript .tex file.")
tex = Path(sys.argv[1]).read_text(encoding="utf8")
getcontext().prec = 64
TOOLS = Path(__file__).resolve().parent

def run(name):
    return subprocess.check_output(
        [sys.executable, "-B", str(TOOLS / (name + ".py"))], text=True
    ).strip().splitlines()

def rows(label):
    anchor = r"\label{" + label + "}"
    assert tex.count(anchor) == 1, label
    body = tex.split(anchor)[1].split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    return [[c.strip() for c in line.split("&")]
            for line in body.split(r"\\") if "&" in line]

def number(cell):
    return re.sub(r"[+{}$ ]|\\mathbf", "", cell)

def rounded(n, places):
    return format(D(str(n)).quantize(D(10) ** (-places), rounding=ROUND_HALF_UP), "f")

dimer = run("dimer")
tab = rows("tab:dimer-thermo")
assert len(tab) == 8
assert r"e{+}0.01" in tab[0][0] and r"e^2{-}0.01" in tab[-1][0]
for i, (cells, row) in enumerate(zip(tab, dimer[:8], strict=True), 1):
    got = [number(c) for c in cells]
    got[0] = got[0].split("(")[0]
    expect = [rounded(v, n) for v, n in zip(row.split()[:6], [4, 5, 6, 6, 6, 6], strict=True)]
    assert got == expect, (i, got, expect)
print("PASS Table 1. Dimer quadrature, 8 x 6 entries.")

sieve = run("linear_sieve")
levels = ["1/2", "4/7", "3/5", "5/8", "2/3", "1"]
for i, (cells, row, th) in enumerate(zip(rows("tab:chen-sieve"), sieve[1:7], levels, strict=True), 1):
    got = [number(c) for c in cells]
    theta = Fraction(th)
    level = D(theta.numerator) / theta.denominator
    assert rounded(level, 7) == row.split()[0]
    expect = [th, rounded(9 * level, 3)] + [rounded(v, 6) for v in row.split()[1:]]
    assert got == expect, (i, got, expect)
for v in sieve[0].split()[1:]:
    assert rounded(v, 6) in tex
print("PASS Table 2. Sieve quadrature, 6 x 7 entries and two costs.")

phase = run("phase")
expect = []
for line in phase:
    prefix, data = line.split("[")
    members, tail = data.split("]")
    c = tail.split()
    expect.append(prefix.split() + [str(len(members.split(","))), c[1], c[0], c[3], rounded(c[4], 6)])
got = rows("subsec:phase")
assert got == expect, (got, expect)
assert 23 - 2 * 1009 == -3 * 5 * 7 * 19
assert rounded(1009 * (D(1) - D(1) / 1009) ** (2**12), 0) == "17"
print("PASS Section 5.4. Four unfiltered lists, 4 x 8 entries and two first-row observations.")

bounds = run("sieve_bounds")
bounds4 = re.findall(r"\d{13}", bounds[1])[:2]
assert len(bounds4) == 2
for v in bounds4:
    assert "0." + v in tex
assert r"D_1(0.490)<0<D_1(0.491)" in tex
assert r"D_4(0.524)<0<D_4(0.525)" in tex
assert "PASS signs" in bounds[-1]
print("PASS Equation (A.3) and both sign brackets.")

t = rows("tab:du-comparison")
assert len(t) == 6 and all(len(r) == 4 for r in t)
assert t[0][1] == r"fixed $U_*=H/(c_- S)$" and t[0][3] == "fixed ($M$-indep.)"
ell = D(3012) * D(10).ln()
U = ell * ell.ln() / ell.ln().ln().ln()**2
for cells, value in zip(t[1:4], (ell / D("1.03883"), U, ell**6), strict=True):
    mantissa, power = re.fullmatch(r"\$([0-9.]+)\\cdot\s*10\^\{?([0-9]+)\}?\$", cells[3]).groups()
    assert value.adjusted() == int(power) and rounded(value.scaleb(-int(power)), 2) == mantissa
assert t[4][3] == r"$10^{3012\delta}$"
assert re.findall(r"\d+\.\d+", t[5][3]) == [
    rounded(3012 * D(v), 2) for v in ("0.321", "0.323")
]
print("PASS Table 3. Five rounded sizes and both symbolic size entries at M = 10^3012.")

