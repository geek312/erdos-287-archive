# A prime-power certificate beyond 10,000 bits

The target statements are in `LongCuts.lean`. The input is a strictly increasing
sequence of integers greater than one whose reciprocal sum is one. If all gaps
are at most two, its length and maximum must satisfy

\[
k>17292\cdot10^{3007}>2^{10003},\qquad M>4\cdot10^{3011}>2^{10004}.
\]

These bounds concern a finite initial range only. They give no conclusion
about representations beyond both cutoffs.

## Why adjacent omissions give a certificate

Let \(q>2436559\) be prime, \(s\ge1\), and \(z=6q^s\). Suppose that
\(p=z+1\) is also prime. For any candidate with \(z<M\le ez\), the
first denominator is strictly below \(M/e+1\), so it is at most \(z\).
Moreover \(M<17q^s\) and \(M<3p\). With

\[
 B(K)=\sum_{j=1}^K\frac{\operatorname{lcm}(1,\dots,K)}{j},
\]

we have \(B(16)=2436559<q\) and \(B(2)=3<p\). The prime-power
obstruction excludes \(z\) and \(z+1\) simultaneously, contradicting
the gap bound. This is the existing theorem `Erdos287.Power.pair_interval`.

The new certificate uses the conservative integer interval
\((z,\lfloor271z/100\rfloor]\). Each row starts at or below the previous
right endpoint. The first interval reaches back to \(224\cdot10^{1998}\),
where the earlier 4,172-row certificate applies. The last interval reaches
at least \(4\cdot10^{3011}\). The arity estimate then follows from
\(4323M<10000k\), already proved in `Erdos287.Power.sharp_density`.

## The two primality tests

For the small prime \(q<2^{40}\), each row includes a recursive Lucas proof
whose leaves are 2. For \(p=6q^s+1\), put \(w=a^{q^{s-1}}\bmod p\)
and \(u=w^q\bmod p\). The recorded base \(a\) is required to satisfy

\[
 u^6=1,\quad u^3\ne 1,\quad u^2\ne 1,\quad w^6\ne 1\pmod p.
\]

The three exclusions test the prime factors 2, 3 and \(q\) of \(p-1\).
The Lean proof applies the full Lucas criterion. The repeated powering
in `LongTest.lean` uses a short exponent at each step, even when the
modulus exceeds 10,000 bits. The 2,362 rows are split into 148 Lean
modules. Their tests reduce using `decide +kernel`. The proof of
`LongPower.chain` joins the resulting intervals by a balanced tree.

## Reproduction

Use the project root with Lean 4.33.1, the pinned project dependencies
and Python 3.12 or later. Build the main project first. In the project
environment run

```sh
ulimit -s 65536
python3.12 -B verification/ladder/generate.py
python3.12 -B verification/ladder/check_ladder.py --jobs 4
```

The first command after the stack setting regenerates the expected source
strings in memory and compares them to the supplied files. The second
rebuilds every module of the extension, replays each with `leanchecker`,
checks all signatures and axiom dependencies, and records SHA-256 digests.
A successful full pass writes `LadderAudit.json` and checks the signature
record `LadderTypes.txt`. The audit also permits a streamed production
build so the same cold checks can begin as candidates arrive. An ordinary
reproduction requires no search or streaming.

The optional `search.py` and `witness.py` scripts use gmpy2. Their output
only selects candidate data for Lean. The rows of `witnesses.tsv` are sorted
by their zero-based index and give the index, exponent, prime base and Lucas
witness in that order. No probability estimate is used in the proof.
