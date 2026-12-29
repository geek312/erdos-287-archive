# What remains for Theorems 1.2 and 1.3

The [main declarations](../Paper287/Construction.lean) are conditional. For $e<\rho<e^2$, $C>0$ and all sufficiently large $M$, fix the cutoffs in the paper and put $L=\lfloor M/\rho\rfloor$. Write $V$ for the even reserve $\mathcal R$, $R=S_Y$ for the smooth reservoir and $H=R(S_Y)$ for its reciprocal mass. [Manuscript](../Paper287/Manuscript.lean) defines these arithmetic sets, including the prescribed omissions $B$ and the top strip.

## How to read the main declarations

* `weighted_and_unweighted` takes a specified sequence of reserves and the eventual finite `Inputs` for that sequence. Its [conclusion](../Paper287/Counting.lean) includes $-P'(b)=\log\rho-1$, positive entropy $s=P(b)+b(\log\rho-1)$, eventual nonemptiness of the weighted family, its inclusion in the unweighted family, and convergence of both normalized logarithms to $s$.
* `both_rates` constructs a sequence of middle-half reserves. `theorem_1_2` gives just the unweighted conclusion. They take `Uniform ρ C`, which requires the three estimates below for every eligible middle-half reserve at each sufficiently large size. The eligible class is nonempty by [BinaryChoice.eventual](../Paper287/BinaryChoice.lean).
* For the unweighted conclusion alone, `unweighted_rate` accepts eventual existence of a single eligible reserve satisfying the estimates at each size.

The [printed types and axiom lists](../audit/ExtendedTypes.txt) record the actual quantifiers. None of these hypotheses postulates weighted solutions, their count, an exact hit of a prescribed rational target, a finite tilt, or an asymptotic pressure formula.

## Three remaining arithmetic estimates

1. **Retention.** The total reciprocal mass of the odd divisors of $Q_Y$ in the interior of the interval is at most $2H$ after comparison with the surviving reservoir. This allows the top strip to cost at most $H/20$. The paper proves a sharper asymptotic comparison.
2. **Simultaneous multiples.** [Incidence.Counts](../Paper287/Incidence.lean) specifies the uniform lower count $K$ for each base $m\in T$ and each odd prime $q\le Y$. A [candidate](../Paper287/Completion.lean) in $R\cup E$ must be positive, divisible by $m$ and $q^{v_q(Q_Y)}$, and at most $mD$. Here $E$ accounts for allowed losses, $m\le L$, and $t$ bounds the number of divisors at each site. For $\kappa=(1+\exp(\rho\log 3))^{-2}$ the two size tests together read

$$
 |T|K \ge t\left(|E|+\max\left\{16D^2\frac{\log Q_Y}{4\kappa},\sqrt M\log M\right\}\right).
$$

   The first term controls the high frequencies. Counting incidences at $q=3$ alone with the second test gives $|R|\ge\sqrt M\log M$ and $MH^2\ge\log^2 M$. The latter test is consistent with the estimates in §3, where $|T|K=M^{1-o(1)}$, $t=M^{o(1)}$, $D=M^{1/3}$ and $|E|\le M^{1-\delta}+O(1)$.
3. **Odd cofactor pools.** [StripSupply.OddPools](../Paper287/StripSupply.lean) requires eligible sites for all the layers of the first three stages. Stage 1 takes the separated-phase count with $2K\tau^2>\log q$. Stage 2 needs $q-1$ nonzero terms, or cofactors in an interval of diameter less than $q$ and at least $9\sqrt q$ terms. Stage 3 needs $q-1$ terms prime to $q$. The cofactor divisibility requirements are stated in the definition. For the short alternative, the paper's lower bound divided by $\sqrt q$ tends to infinity. [Residues](../Paper287/Residues.lean) allows variable subset sizes. It does not prove the sharper fixed-cardinality theorem quoted in the paper.

These are open proof obligations for the particular sets in the manuscript. Checking a conditional theorem does not certify those estimates. The sharp density equivalents of Theorem 1.3 and the uniform asymptotic multiplicity of Theorem 1.1 also lie outside this reduction.

## What the construction proves

**Even sites.** [OddDense](../Paper287/OddDense.lean) starts with 47 divisors of $Q_{23}=334639305$. Their successive ratios are at most $3/2$. Overlapping intervals propagate this bound to $[5,Q_Y/5]$ for every $Y\ge23$. [BinaryChoice](../Paper287/BinaryChoice.lean) constructs the middle-half sites. [EvenReserve](../Paper287/EvenReserve.lean) proves exact weights and the eventual $H/40$ budget. The even reserve requires divisibility of the odd cofactors by $Q_Y$, with no squarefreeness condition.

**Denominator descent.** [Schedule](../Paper287/Schedule.lean) bounds every exact site by divisibility in the initial product. [Pools](../Paper287/Pools.lean) and [PrimeSupply](../Paper287/PrimeSupply.lean) construct the ordered layers. When the current product is $D=qd=q^fk$, a cofactor sum equal to $(D\beta)k^{-1}$ modulo $q$ gives

$$
 d\left(\beta-\sum_n 1/n\right)=\left(D\beta-\sum_n D/n\right)/q\in\mathbb Z .
$$

[Descent](../Paper287/Descent.lean) proves that each chosen $n$ divides $D$ but cannot divide $d$, preventing reuse even across repeated factors of the same prime. The final denominator is $Q_Y$.

**Frozen sites.** [LargeTail](../Paper287/LargeTail.lean) and [Exceptional](../Paper287/Exceptional.lean) give $|B|=o(M)$. [PrimeBand](../Paper287/PrimeBand.lean) and [SmoothSparse](../Paper287/SmoothSparse.lean) give $H\to0$ by a second-moment argument. [Geometry](../Paper287/Geometry.lean) and [Isolation](../Paper287/Isolation.lean) freeze the mandatory omissions, the eligible top-strip sites, both reserves, their neighbours and the endpoints. This is a sufficient subset of the larger frozen set in §5.3.

**Lattice hits.** [SmoothHit](../Paper287/SmoothHit.lean), [MajorArc](../Paper287/MajorArc.lean) and [Radius](../Paper287/Radius.lean) derive exact hits throughout the central grid window. After centering, each normalized factor has cubic imaginary error. The product has nonnegative real part on the small arc, the zero frequency contributes one and the remaining absolute contribution is less than one.

**Counting.** [Variance](../Paper287/Variance.lean) proves a direct bound $\operatorname{Var} R(D')\le \frac14\sum_{n\ \mathrm{free}} n^{-2}$ for all tilts. [TiltLimit](../Paper287/TiltLimit.lean) derives convergence of the finite saddle and uniqueness of the limiting saddle. [BulkBounds](../Paper287/BulkBounds.lean) proves existence before logarithms are taken. [Counting](../Paper287/Counting.lean) uses the injective recovery of bulk deletions and the partition upper bound in [Transfer](../Paper287/Transfer.lean).

The ordinary sum in Theorem 1.2 is constrained to $[1,1+M/Q_Y)$. Equality for the rounded weights does not imply equality for the original reciprocals.
