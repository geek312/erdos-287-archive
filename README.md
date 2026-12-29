# Reciprocal sums with denominator gaps at most two

Source companion to Junlong Xing, *Reciprocal sums with denominator gaps at most two: Exact rates, prime congruences and Erdős Problem #287* (December 2026).

[Erdős Problem 287](https://www.erdosproblems.com/287) asks whether every representation of one by distinct unit fractions with denominators greater than one has a gap of at least three. **This archive does not settle the problem.** The weighted construction and the near-unit families in the paper do not give a counterexample.

## Four-stage construction

[Construction.lean](Paper287/Construction.lean) gives a conditional proof of both exponential rates, including eventual nonemptiness of the weighted family. The remaining hypotheses are three estimates on the sites in the paper. [The statement guide](docs/FOUR_STAGES.md) lists them with their quantifiers. The even reserves, the tilt, the variance estimate and the subset selections are proved within the development.

## What is proved

| Paper | Formal scope |
| --- | --- |
| Theorem 1.5 and Lemma 2.1 | [General wall identities](Paper287/Walls.lean), [finite incidence bound](Paper287/Windows.lean) and [asymptotic consequences with a prime-count input](Paper287/Scale.lean) |
| Theorem 1.1 | [Finite high-frequency reduction](Paper287/Completion.lean), [tilted inversion](Paper287/Tilted.lean) and [central-arc positivity](Paper287/MajorArc.lean) |
| Propositions 4.1–4.2 | [Chain factorization](Paper287/Chains.lean), [free sites](Paper287/Finite.lean), [finite cumulants](Paper287/Pressure.lean), [pressure](Paper287/Thermodynamic.lean) and [limiting tilt](Paper287/TiltLimit.lean) |
| Theorems 1.2–1.3 | [Exact family inclusion](Paper287/Rounded.lean) and [counting under explicit site estimates](Paper287/Construction.lean) |
| Propositions 5.3 and 5.5 | [Fourier coverage criterion](Paper287/Fourier.lean), [prime layers](Paper287/Layers.lean) and [coverage limit](Paper287/LayerDensity.lean) |
| Proposition A.3 | [Parity identities and moving intervals through twice the original scale](Paper287/Parity.lean) |
| Finite exclusion in (1.4) | [Lower certificate](verification/ladder/LongCuts.lean) and [upper-bound bridge](verification/classical/Application3011.lean) |
| Tables 1–3, §5.4 and (A.3) | [Numerical checks](docs/NUMERICS.md) |

Read [the scope by statement](docs/COVERAGE.md) before citing a formal result. Theorems 1.1–1.3 have no complete formal proofs here. The finite interval remaining in (1.4) has not been exhaustively checked.

## Check the paper proofs

Use a 64-bit Linux environment with Git, elan, Python 3.12 and [Lean 4.33.1](lean-toolchain). Keep [lake-manifest.json](lake-manifest.json) pinned, including Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The first build needs network access and space for dependencies.

```sh
ulimit -s 65536
lake exe cache get
lake build Paper287
python3.12 -B tools/check_paper.py --jobs 2
```

The [main entry point](Paper287.lean) covers Sections 1–5. The appendix target adds a larger historical dependency graph. To include it, run

```sh
lake build Paper287.Parity
python3.12 -B tools/check_paper.py --parity-only
```

After both builds, `--with-parity` checks all 41 modules in one run. The checker verifies the printed types and axioms of 274 public theorem declarations and replays each module in the kernel. See [selected output](evidence/four-stage-checks.txt) and [scope of the verification](docs/VERIFICATION.md). These declarations include elementary lemmas and conditional implications.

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
