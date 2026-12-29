# Guide to the proofs and calculations

Numbers refer to Junlong Xing, *Reciprocal sums with denominator gaps at most two: Exact rates, prime congruences and Erdős Problem #287*, December 2026. Section 6.3 of the paper points to this archive.

## Direct formalizations

Both statements in [Paper287/Finite.lean](../Paper287/Finite.lean) use rational sums. Their [printed types and axiom lists](../audit/Paper287Types.txt) give the exact hypotheses. The only reported logical dependencies are `propext`, `Classical.choice` and `Quot.sound`.

**Theorem 1.5(i), unit-mass specialization.** `Paper287.domain_walls` assumes `Erdos287.IsExceptionalSet A`. Put $L=\min A-1$, $M=\max A$, $B_A=(L,M]\setminus A$ and $W=\{n:n,n+1\in A\}$. It proves both identities at $R(A)=1$, including

$$
\sum_{n\in W}\frac1n+\sum_{n\in B_A}\frac1{n(n-1)}
=2-\sum_{L<n\le M}\frac1n-\frac1M.
$$

The paper also proves the identities at general mass. That extension and the robust short-interval estimate in Theorem 1.5(ii) are paper arguments.

**Proposition 4.1(ii), finite implication.** `Paper287.free_bits` assumes $L+1<M$, isolated forbidden sites $B$ missing the endpoints, and a given set $U$ of odd interior sites outside $B$ and both shifts. Removing $U$ from $S=(L,M]\setminus B$ preserves both endpoints and coverage of every adjacent pair. The remaining sum is one precisely when $R(U)=R(S)-1$. This implication does not construct $U$ or supply a counting result.

## The finite interval in (1.4)

**Lower bound, Lean 4.33.1.** The [base cases](../Erdos287PrimeTheory/SmallDenominators.lean) through $M=157$ are followed by the [prime certificate](../Erdos287_Prime_Certificate.lean), the [transfer to denominators](../Erdos287PrimeTheory/DenominatorTransfer.lean) and [assembly through $2\cdot10^{200}+1$](../Erdos287PrimeTheory/Erdos287UpTo2e200.lean). The [Proth extension](../Erdos287PrimeTheory/ProthExtension.lean) and [integration](../Erdos287/Scheme9Integration.lean) reach $493\cdot10^{200}$. The [first chain](../Erdos287/Scheme9PrimePowerChain.lean) contains 4,172 rows. The [last chain](../verification/ladder/LongChain.lean) adds 2,362 rows in 148 blocks. In [LongCuts.lean](../verification/ladder/LongCuts.lean), `Erdos287.LongPower.ordered` yields

$$
4\cdot10^{3011}<M,\qquad 17292\cdot10^{3007}<k .
$$

See the [ladder instructions](../verification/ladder/README.md) and [printed statements](../audit/LongCutsTypes.txt). A separate [cofactor check](../Erdos287/Scheme17MITM10e9.lean), `a3_mitm_chain_13045_10000000000`, covers $13045\le M\le10^{10}$. The two independent Python window checks read the [first](scheme16-mitm-windows.json) and [second](scheme17-mitm-windows.json) records. The lower bound starts below this separate range.

**Upper bound, Lean 4.35.0.** [Peng's paper](https://hexagonmath.org/pdf/2612.00039v1) distinguishes the 26-group analytic argument from the 145-group formal argument. [Application3011.lean](../verification/classical/Application3011.lean) imports a port of the lower certificate and uses the 145-group upper cutoff. `Erdos287.FiniteCriterion.interval3011` gives the interval, and `Erdos287.FiniteCriterion.criterion3011` reduces the original statement to emptiness of the survivor set. The [reproduction instructions](../verification/classical/README.md) use a separate pinned checkout. The remaining set has not been exhaustively tested.

## Analytic scope

| Paper location | Related material | Limits of the evidence |
| --- | --- | --- |
| §2, parity and prime intervals | [Parity lock](../Erdos287/Scheme2ParityLock.lean) and [envelope](../Erdos287/Scheme3EnvelopeAndPrimePowers.lean) | The formal implications take prime supply as input. The paper applies [Jia](https://doi.org/10.4064/aa-76-1-21-84) to a class allowing exceptions. |
| §3, Theorem 1.1 | Sparse odd smooth denominators | The local limit estimate with shifted deletions is proved on paper. |
| §4, pressure and entropy | [Dimer quadrature](../tools/dimer.py), Table 1 | The numerical integration illustrates the limiting tilt. Proposition 4.2 and the entropy argument are analytic. |
| §5, Theorems 1.2 and 1.3 | [Short-cofactor examples](../tools/phase.py), §5.4 | Theorem 1.2 counts near-unit sums with true congruences through $M/(\log M)^6$. Theorem 1.3 uses exact equality for perturbed weights. Its construction, including Proposition 5.3, is a paper proof. The four unfiltered examples illustrate phases only. |
| Appendix A.1–A.2 | [Grouped Gram inequality](../verification/Scheme13GroupGram.lean) and [sparse rigidity](../Erdos287/Scheme19SparseRigidity.lean) | The grouped obstruction assumes the stated inequalities. The short-convolution estimate is an analytic argument with ineffective constants. |
| Appendix A.3 | [Shifted primes](../Erdos287PrimeTheory/ChenMobius287.lean), [parity identities](../Erdos287PrimeTheory/ParityModelObstruction.lean), [moving intervals](../Erdos287PrimeTheory/Scheme18UnconditionalMobius.lean) | [MovingIntervals](../Erdos287PrimeTheory/Scheme17MovingInputs.lean) uses an upper endpoint at most $N$. The paper extends the normalized estimate to $2N$ for each fixed $0<\theta<1$. Table 2 and the enclosure (A.3) concern the sieve functional. |
| Appendix A.4 | [Co-subset sparsity](../Erdos287/Scheme19CoSubsetSparsity.lean) and [coupling](../Erdos287/Scheme19ThreeTierCoupling.lean) | The collision, energy and denominator comparisons are scoped to the specified tests. Table 3 compares illustrative sizes. |

[Verification record](VERIFICATION.md) distinguishes this release's checks from historical replays. [Numerical methods](NUMERICS.md) explains rounding and model assumptions.
