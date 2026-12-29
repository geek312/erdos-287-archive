# Numerical companion

From the repository root, use Python 3.12 with the versions in [requirements.txt](../requirements.txt). The reference platform used Python 3.12.9 on Linux.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B tools/check_tables.py
```

The checker reruns four programs, compares [reference output](../evidence/), and tests the rounded columns of the two tables. For the integer sign checks alone, `python3.12 -B tools/sieve_bounds.py` uses only the standard library. None of these programs depends on the Lean build.

The optional [source comparison](../tools/check_manuscript.py) takes the December 2026 final TeX file. It reads the tables as text without invoking TeX. It checks 48 entries in Table 1, 42 in Table 2 and 32 in the four examples of §5.4. It also checks the displayed sizes in Table 3, equation (A.3) and the sign brackets. Changes to TeX layout or labels can require a parser update.

```sh
python3.12 -B tools/check_manuscript.py /path/to/erdos287_reciprocal_sums_gaps_at_most_two.tex
```

## Table 1. Dimer model

[The quadrature](../tools/dimer.py) uses $u=\exp(-b/x)$, $\mu(u)=(1+\sqrt{1+4u})/2$, and $p(u)=(1-(1+4u)^{-1/2})/2$. It solves $\int_{1/\rho}^1 p(u)\,dx/x=\log\rho-1$ for $b$ and computes $\int\log\mu(u)\,dx+b(\log\rho-1)$. The inputs at the two ends are $e+0.01$ and $e^2-0.01$. The program prints $\rho$, the tilt, omission mass, entropy, limiting scaled variance, slack and entropy in bits. Only the first six fields enter Table 1. The final line separately evaluates the near-crystal formula at $\rho=7.388$. These are double-precision diagnostics.

## Section 5.4. Local phase examples

[The enumeration](../tools/phase.py) uses $K=\operatorname{round}(C\log p)$ and all odd $m$ with $K/3<m\le K$. The manuscript specifies this unfiltered list. The examples illustrate phases on short lists and do not simulate the construction of Theorem 1.3. Recovering the actual sieved set would require the interval and exclusion data. For each $(p,C)$ the program prints $K$, the list, the minimum integer sum of squared least absolute residues, its least minimizing multiplier, the minimum divided by $p^2$, the number of missed residues and the Fourier norm. The sets and minima use exact integers. The cosine products use floating point.

## Table 2. Linear sieve

The table displays $\theta$, $9\theta$, the two terms before subtraction and the three margins. Normalize by removing $e^\gamma$ from the standard linear sieve functions $f,F$ and set $A(s)=se^{-\gamma}f(s)$, $B(s)=se^{-\gamma}F(s)$. On $1\le s\le2$ set $A=0$, $B=2$. For $s>2$ use

$$ A'(s)=B(s-1)/(s-1),\qquad B'(s)=A(s-1)/(s-1). $$

With $a=1/9$, $c=37/100$, evaluate

$$
I=\int_a^{1-2c}\frac{\log((1-t-c)/c)}{t(1-t)}\,dt,\qquad
D_k(\theta)=\frac{A(9\theta)}{\theta}
-\int_a^c\frac{B(9(\theta-t))}{2t(\theta-t)}\,dt-kI .
$$

[Dense numerical integration](../tools/linear_sieve.py) uses the method of steps. Each row prints the level, the two terms before subtraction and $D_0,D_1,D_4$. The endpoint $\theta=1$ evaluates only this functional. The divisibility law of the parity model assumes fixed $0<\theta<1$. The last two root labels 3 and 4 index the zero-based tuple returned by `values`. They correspond to $D_1$ and $D_4$. The estimated $I$ is $0.20350417760660008$.

### Why the interval signs hold

[The integer program](../tools/sieve_bounds.py) uses a separate enclosure argument. Put $m=42000$ and store integer lower and upper bounds in units of $10^{-13}$. The functions $A,B$ are nonnegative and nondecreasing by induction on the delay intervals. On a mesh cell $[i/m,(i+1)/m]$ write $j=i-m$. The increment of $A$ is between $B(j/m)/(j+1)$ and $B((j+1)/m)/j$, by bounding numerator and denominator separately. Exchange $A,B$ for the second increment. Round every lower increment down and every upper increment up.

Substitute $x=9t$ in both integrals. The logarithm is $2\operatorname{atanh}z$ with $z=(2.34-x)/(9-x)$, decreasing from a positive value to zero. Sum positive odd terms through degree 15, bounding the remainder above by $2z^{17}/(17(1-z^2))$. Use opposite endpoints for decreasing and increasing factors in the two positive integrands. At $n=9\theta m$ the second integral's cell $i$ has contribution between

$$
\frac{9m B((n-i-1)/m)}{2(i+1)(n-i)}
\quad\text{and}\quad
\frac{9m B((n-i)/m)}{2i(n-i-1)}.
$$

All requested endpoints are mesh nodes. For subtraction the upper bound on the cost enters the lower bound on the margin. The [integer record](../evidence/sieve_bounds.txt) gives

$$
0.5369472922790\le D_4(4/7)\le0.5371625629727.
$$

There are sign changes for $D_1$ between $0.490$ and $0.491$, and for $D_4$ between $0.524$ and $0.525$. Continuity brackets a zero in each case. Uniqueness, the analytic distribution estimates, error control and the existence of prime pairs are separate questions.

## Table 3. Sizes of cofactor intervals

At the illustrative scale $M=10^{3012}$ the checker uses 64-digit decimal arithmetic for the logarithms, powers and printed rounding. It checks five rounded sizes and the fixed and symbolic entries in the size column. These are comparisons of formulas at one scale. Their numerical agreement does not imply a prime pair in any specific interval.
