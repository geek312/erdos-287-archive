# Reciprocal sums with denominator gaps at most two

Source companion to Junlong Xing, *Reciprocal sums with denominator gaps at most two: Exact rates, prime congruences and Erdős Problem #287* (December 2026).

[Erdős Problem 287](https://www.erdosproblems.com/287) asks whether every representation of one by distinct unit fractions with denominators greater than one has a gap of at least three. **This archive does not settle the problem.** The weighted construction and the near-unit families in the paper do not give a counterexample.

| In the paper | Where to look |
| --- | --- |
| Theorem 1.5(i) at unit mass and Proposition 4.1(ii) for a given set of odd sites | [Direct Lean proofs](Paper287/Finite.lean) and [declarations with axioms](audit/Paper287Types.txt) |
| Finite exclusion in (1.4) | [Lower certificate](verification/ladder/LongCuts.lean) and [upper-bound bridge](verification/classical/Application3011.lean) |
| Tables 1–3, §5.4 and (A.3) | [Numerical checks](docs/NUMERICS.md) |
| Analytic results and related historical formalizations | [Scope by statement](docs/COVERAGE.md) and [verification history](docs/VERIFICATION.md) |

Theorems 1.1–1.3, the asymptotic part of Theorem 1.5 and Appendix A have no complete Lean proofs in this repository. The lower certificate and the independent upper bound reduce the remaining question to a finite range. No exhaustive test of that range is claimed.

## Start with the two finite lemmas

Use a 64-bit Linux environment with Git, elan and the toolchain in [lean-toolchain](lean-toolchain). The root project uses Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Keep [lake-manifest.json](lake-manifest.json) pinned. The first build needs network access and space for Mathlib.

```sh
ulimit -s 65536
lake exe cache get
lake build Paper287
lake env lean -s65536 audit/Paper287Audit.lean
lake env leanchecker --verbose Paper287.Finite
```

Read [Paper287/Finite.lean](Paper287/Finite.lean). The audit prints both signatures and the axiom lists. The [recorded output](audit/Paper287Types.txt) lists `propext`, `Classical.choice` and `Quot.sound`. The paper target imports only the needed part of the historical code.

## Check the numerical examples

Install the Python dependencies as described in [Numerical methods](docs/NUMERICS.md). Run the first command to check the archived output. The second compares fresh calculations against an independently obtained copy of the final TeX source.

```sh
python3.12 -B tools/check_tables.py
python3.12 -B tools/check_manuscript.py /path/to/erdos287_reciprocal_sums_gaps_at_most_two.tex
```

## Reproduce more of the project

| Goal | Entry point |
| --- | --- |
| Recompute the numerical tables and rigorous bounds for one model | [Numerical methods](docs/NUMERICS.md) and [reference outputs](evidence/) |
| Find the historical theorem behind a statement | [Coverage by section](docs/COVERAGE.md) and [signature probes](audit/) |
| Recreate the finite Lucas certificates | [Ladder instructions](verification/ladder/README.md) |
| Connect to the 145-group upper bound | [Independent Lean 4.35.0 project instructions](verification/classical/README.md) |
| Interpret the checks performed for this snapshot | [Verification record](docs/VERIFICATION.md) |

For the historical build and signature checks, run from the same directory with Python 3.12. Keep Python assertions enabled.

```sh
ulimit -s 65536
lake build
lake build Erdos287.Scheme24CrtBound Erdos287PrimeTheory.Scheme24UnconditionalMain
lake build Erdos287.Scheme14SplitQuantity Erdos287GapTheory \
  Erdos287GapTheory.Distribution.Donor.LargePrimeGaps verification.entropy.Scheme13Complete
python3.12 -B tools/replay.py --jobs 4
python3.12 -B audit/scheme16_mitm_windows.py
python3.12 -B audit/scheme17_mitm_10e9.py
python3.12 -B verification/ladder/generate.py
```

The historical import roots stop before the two separate Scheme 24 targets. The last command compares generated source against the shipped files in memory. For a full ladder replay use a disposable copy after the build, since the check replaces its historical audit record.

```sh
python3.12 -B verification/ladder/check_ladder.py --jobs 4
python3.12 -B tools/replay.py --ladder --jobs 4
```

The [classical bridge](verification/classical/) uses a separate checkout of [Peng's project](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef). Keep its tools and objects separate from the root build. The finite lower bound and a finite upper bound leave a remaining interval, for which no exhaustive check is claimed.

## Distribution

Verify an unmodified release with `sha256sum -c SHA256SUMS` before running commands that regenerate evidence. The archive includes sources, witnesses, selected audit data and package pins. The paper is distributed separately. This repository excludes build products and dependency caches. Historical filenames and module layout are preserved for replay. Read [THIRD_PARTY.md](THIRD_PARTY.md) alongside the [MIT license](LICENSE) for the original project code.
