# A separate Lean 4.35 proof environment

These files extend the 145-group proof in [Xuyang Peng's companion
project](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
They do not change the toolchain or imports of the original Lean 4.33.1 project.
The 26-group analytic theorem in [Peng's preprint](https://hexagonmath.org/2612.00039v1)
is not a premise of these files.

## Entry points

The quantitative proof in `Divisors287/` is independent of the finite
search. To read it from the conclusions back to the inputs, start with
the following files.

| File | Mathematical content |
| --- | --- |
| Gaps | Lower bound on the number of disjoint missing pairs for any representation of one |
| Results | A defect or a large divisor, the near-linear estimates and the fixed-rational bound |
| Growth, Consequences | Removal of fixed logarithmic powers, effective estimates and finiteness |
| Defects, GapMass, Families, Survival | Counting omissions, denominator arithmetic, passage to ordered gaps |
| Supply, SieveCount, Normalization | Import of the actual classical moment budgets, with constants uniform in the maximum |
| Edge, Popular, PositiveMass, Budget | Select one pair of forms on a large subfamily and quantify its size |
| SharpBox, Incidence, FourRows, RootBox | Fourth moment by coordinatewise least common multiples with fifteen possible prime-incidence patterns |
| BoxSum, WeightMean | Two weaker estimates that do not use squarefreeness or do not use the short support, respectively |

The finite calculation has a separate dependency chain. Common.lean proves
the finite-set criterion for an abstract tail threshold. Application.lean
instantiates it with the external theorem. Application3011.lean combines
this bound with the new Lucas certificates in the same Lean environment.
It also proves the gap conclusion outside the residual interval for the
original real reciprocal identity. None of these files evaluates the
powerset in the finite criterion.

## Reproduction

Run the following in a clean shell using Python 3.12 and the Lean
toolchain selected by the referenced upstream checkout. Keep the original
project on Lean 4.33.1. Use an external directory for the independent
checkout and a separate, writable work directory. Start in this project's
root. The first two Python invocations refer to distinct audit tasks.
The quantitative one can also be run by itself.

```sh
set -eu
root=$PWD
work=$(mktemp -d)
up=$work/peng
git clone https://github.com/Galuisss/erdos-287-lean.git "$up"
git -C "$up" checkout --detach 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef
ulimit -s 65536
(
  cd "$up"
  lake exe cache get
  lake build Erdos287 Erdos287.ClassicalDI.FinalAudit
  lake env lean Erdos287/ClassicalDI/FinalAudit.lean
)
cd "$root"
python3.12 -B verification/classical/audit_quantity.py \
  --upstream "$up" --work "$work/count" --jobs 3
python3.12 -B verification/classical/audit_classical.py \
  --upstream "$up" --work "$work/bridge" --mode full --jobs 4
python3.12 -B verification/classical/audit_ladder.py \
  --upstream "$up" --bridge "$work/bridge" --work "$work/ladder" --jobs 4
```

Each build uses the imported project's pinned dependencies and a separate
object directory. No 4.33.1 object is passed to 4.35.0. The build scripts
check the upstream revision's source fingerprint. A Git archive of the
pinned tree also works when the ordinary package checkouts have been
prepared at their manifest revisions. The upstream source contains an
existing opaque definition of a symbolic power of two in Parameters.lean.
It has a body, a proved value and no new axiom. No such declaration was
introduced in the added modules.

For the lower certificate, audit_classical.py copies relevant local
source modules into a new module hierarchy. It extracts the quadratic
envelope and ordered cutoff statements without importing unrelated
development. The bridge uses the repository's original declaration names.
The newer ladder uses a second module prefix. All name changes and
source selections are performed by the supplied scripts. The upstream
sources, the local baseline and the generated proof objects are separate.

The pin and checksum protect source identity. As with any Lean build,
trust in the compiler and the supplied dependency builds is distinct from
inspecting the logical assumptions of a theorem. The audits use both
kernel replay of new modules and printed axiom closure.

