# Guide to the proofs and calculations

References follow Junlong Xing, *Reciprocal sums with denominator gaps at most two: Exact rates, prime congruences and Erdős Problem #287*, December 2026. The extended manuscript keeps the numbering of the original release. Use [the exact statements](../audit/ExtendedTypes.txt), [the original two declarations](../audit/Paper287Types.txt) and [the appendix statements](../audit/ParityTypes.txt) to check all quantifiers.

## Section 2. Walls and prime windows

**Theorem 1.5(i), Lemma 2.1 and (2.1).** [Walls](../Paper287/Walls.lean) proves that `Cover` expresses (1.2), then proves both identities for arbitrary reciprocal mass. The first identity uses the bijection between omitted sites and occupied sites followed by an omission. The second retains the exact correction, whose upper bound telescopes. `wall_ceiling` includes the logarithmic lower comparison at mass one. `no_large_prime_multiple` works for any set of positive denominators up to $M$ with mass one and $M>44$, without a spacing condition. [Finite](../Paper287/Finite.lean) keeps the original unit-mass interface.

**Theorem 1.5(ii).** Let $b$ count starts in $(M/4,M]$ with fewer than $t$ primes in the next $h$ sites, $r$ count occupied prime or twice-prime sites in the upper half and $w$ count walls there. [Windows](../Paper287/Windows.lean) proves the unconditional finite inequality

$$
tM\le 4thw+t(8b+4h+2)+4hr.
$$

Each window without a wall contains a fully occupied parity class. Every site occurs in at most $h$ windows. [Quarter](../Paper287/Quarter.lean) transfers those estimates to the asymptotic conclusions, with the single-scale input made precise in [Scale](../Paper287/Scale.lean). For $1/20<s<\min(1,1/20+\varepsilon)$, `PrimeInput s c` asks that $b=o(M)$ at $h=\lceil M^s\rceil$, $t=\lceil c M^s/\log M\rceil$ for a fixed $c>0$. Under this input and $r\log M=o(M)$, `walls_power` gives both estimates for every constant below $1/4$. With unit mass, `ratio_power` gives the power saving with coefficient $1/32$. The [Jia estimate](https://doi.org/10.4064/aa-76-1-21-84) that supplies the prime counts remains external to Lean. No effective onset is claimed.

## Section 3. Sparse odd denominators

[Completion](../Paper287/Completion.lean) proves the finite arithmetic in Lemma 3.3. For each base $m$, one prime power fails to divide $m$ times the nearest integer to $h/m$. All candidates for that power are then exceptional. Counting these incidences gives the energy lower bound assuming explicit candidate counts, divisor and size bounds. [Tilted](../Paper287/Tilted.lean) proves existence and uniqueness of the central tilt with its bound, the no-wrap argument and the exact entropy-normalized Fourier inversion for the rational target. [SmoothHit](../Paper287/SmoothHit.lean), [MajorArc](../Paper287/MajorArc.lean) and [Radius](../Paper287/Radius.lean) prove the positivity argument sufficient for existence, given the incidence hypotheses in [the proof guide](FOUR_STAGES.md). **Theorem 1.1 is incomplete.** The smooth and shifted counting estimates, verification of the candidate bounds for this reservoir and the uniform analytic local limit argument remain on paper.

## Section 4. Independent sets and pressure

* **Proposition 4.1.** [Chains](../Paper287/Chains.lean) gives the admissible-set description, separation and coverage by maximal runs, frozen factor, and ordered matrix product over each run for commutative semiring weights. [Finite](../Paper287/Finite.lean) proves the endpoint, gap and mass statements for any eligible odd deletion set, as required in part (ii).
* **Proposition 4.2.** [Pressure](../Paper287/Pressure.lean) proves both finite cumulant identities, positivity of the variance when a positive free site exists, and a unique finite tilt for targets strictly between zero and a feasible mass. [Thermodynamic](../Paper287/Thermodynamic.lean) proves the locally uniform order-zero estimate by comparing monotone transfer products to their Perron factors, and the pressure limit for arbitrary sparse frozen sets. [TiltLimit](../Paper287/TiltLimit.lean) proves locally uniform first-derivative convergence, the two derivative formulas for the limit, strict positivity of the curvature, the unique saddle and positive entropy. [Variance](../Paper287/Variance.lean) gives a direct uniform bound on the variance on any set of free sites. The quantitative derivative error estimates and convergence of the finite second derivatives remain outside this proof.

## Section 5. From weighted solutions to near-unit sums

**Theorems 1.2 and 1.3.** [Rounded](../Paper287/Rounded.lean) uses the paper's actual integer cutoffs and odd lcm. `paper_inclusion` proves the inclusion in the unweighted family for all sufficiently large $M$, uniformly in $L$ and $B$. This includes the strict $M/Q_Y$ error and every required modular reciprocal sum. [Transfer](../Paper287/Transfer.lean) gives the finite entropy comparison. [Construction](../Paper287/Construction.lean) now derives eventual existence and both rates at the unique limiting tilt from [three site estimates](FOUR_STAGES.md). The hypotheses concern the arithmetic inputs of the paper. Their validity for all sufficiently large sizes and the two sharp density equivalents of Theorem 1.3 remain to be formalized. The unweighted family has a near-unit sum. The statement does not imply equality of the true reciprocal sum to one.

**Proposition 5.3.** [Fourier](../Paper287/Fourier.lean) proves inversion, the absolute cosine-product discrepancy bound, and coverage of all residues from a separated-phase count $K$ with $2K\tau^2>\log q$. Eligibility, cardinality and uniform phase estimates for the particular cofactor set still require the paper's argument.

**Proposition 5.5.** [Layers](../Paper287/Layers.lean) proves the phase identity, disjointness, denominator criterion and prime cutoff. [LayerDensity](../Paper287/LayerDensity.lean) proves that the covered proportion tends to $\log 2$ for fixed $C>0$ and $\rho>1$ using the [archived Mertens development](../Erdos287PrimeTheory/Vendor/RoughNormalization.lean). The illustrative examples in §5.4 are checked separately.

## The finite interval in (1.4)

**Lower bound, Lean 4.33.1.** The [base cases](../Erdos287PrimeTheory/SmallDenominators.lean) through $M=157$ are followed by the [prime certificate](../Erdos287_Prime_Certificate.lean), the [transfer to denominators](../Erdos287PrimeTheory/DenominatorTransfer.lean) and [assembly through $2\cdot10^{200}+1$](../Erdos287PrimeTheory/Erdos287UpTo2e200.lean). The [Proth extension](../Erdos287PrimeTheory/ProthExtension.lean) and [integration](../Erdos287/Scheme9Integration.lean) reach $493\cdot10^{200}$. The [first chain](../Erdos287/Scheme9PrimePowerChain.lean) contains 4,172 rows. The [last chain](../verification/ladder/LongChain.lean) adds 2,362 rows in 148 blocks. In [LongCuts.lean](../verification/ladder/LongCuts.lean), `Erdos287.LongPower.ordered` yields

$$
4\cdot10^{3011}<M,\qquad 17292\cdot10^{3007}<k .
$$

See the [ladder instructions](../verification/ladder/README.md) and [printed statements](../audit/LongCutsTypes.txt). A separate [cofactor check](../Erdos287/Scheme17MITM10e9.lean), `a3_mitm_chain_13045_10000000000`, covers $13045\le M\le10^{10}$. The two independent Python window checks read the [first](scheme16-mitm-windows.json) and [second](scheme17-mitm-windows.json) records. The lower bound starts below this separate range.

**Upper bound, Lean 4.35.0.** [Peng's paper](https://hexagonmath.org/pdf/2612.00039v1) distinguishes the 26-group analytic argument from the 145-group formal argument. [Application3011.lean](../verification/classical/Application3011.lean) imports a port of the lower certificate and uses the 145-group upper cutoff. `Erdos287.FiniteCriterion.interval3011` gives the interval, and `Erdos287.FiniteCriterion.criterion3011` reduces the original statement to emptiness of the survivor set. The [reproduction instructions](../verification/classical/README.md) use a separate pinned checkout. The remaining set has not been exhaustively tested.

## Appendix A

* A.1–A.2. The [grouped Gram estimate](../verification/Scheme13GroupGram.lean) and [sparse rigidity](../Erdos287/Scheme19SparseRigidity.lean) are related results with their own inputs. The twisted variance proof is analytic.
* A.3. [Parity](../Paper287/Parity.lean) proves the finite residual identity, the normalization change from $N$ to $2N$, and (A.4) with constant four for integer endpoints through $2N$, for every real $A_0>0$ and fixed $0<\theta<1$. It also proves failure at $\theta=1$ for every $A_0>1$ by taking $d=N$ prime. This uses the historical [unconditional interval theorem](../Erdos287PrimeTheory/Scheme18UnconditionalMobius.lean) and [parity identities](../Erdos287PrimeTheory/ParityModelObstruction.lean). It does not cover all the linear sieve estimates preceding the proposition.
* A.4. The [co-subset sparsity](../Erdos287/Scheme19CoSubsetSparsity.lean) and [coupling](../Erdos287/Scheme19ThreeTierCoupling.lean) modules address particular tests. Table 3 illustrates comparison sizes.

[Verification record](VERIFICATION.md) identifies fresh kernel checks and cached dependencies. [Numerical methods](NUMERICS.md) describes the independent calculations.
