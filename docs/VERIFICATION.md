# Verification record

## Four-stage reduction · 29 December 2026

The [combined check](../evidence/four-stage-checks.txt) on Linux used the pinned Lean 4.33.1 and Mathlib. The build reported 9,340 Lake jobs including dependencies, with the dependency cache available. Each of the 41 paper modules was kernel-replayed with `leanchecker`. The [original two statements](../audit/Paper287Types.txt), [267 main additions](../audit/ExtendedTypes.txt) and [five appendix statements](../audit/ParityTypes.txt) cover 274 distinct public theorems, including lemmas. The recorded signatures and axiom lists match the fresh probes. Only `propext`, `Classical.choice` and `Quot.sound` occur. These checks cover the paper modules and do not replay the entire historical dependency graph. [Read the remaining hypotheses](FOUR_STAGES.md) before citing the rate results.

The prior [extended release](https://github.com/geek312/erdos-287-archive/tree/4dd4d569d12409b10bc5b7b3a6288125bd1fd2f9) and its archived verification record remain available.

## Extended formalization · 29 December 2026

The [release check](../evidence/extended-checks.txt) ran on Linux using the pinned Lean 4.33.1 and Mathlib. The paper target and the appendix target built together (9,315 Lake jobs including dependencies). Existing dependency objects were available, including historical parity modules. Each of the 16 modules under `Paper287/` was kernel-replayed. The project and the selected companion proofs passed. The historical code emits linter warnings. The check does not replay every imported dependency or establish the analytic hypotheses of implications.

| Probe | Theorem declarations | Exact types and axiom lists |
| --- | ---: | --- |
| [Original interface](../audit/Paper287Audit.lean) | 2 | [Original types](../audit/Paper287Types.txt) |
| [Sections 1–5, additions](https://github.com/geek312/erdos-287-archive/blob/4dd4d569d12409b10bc5b7b3a6288125bd1fd2f9/audit/ExtendedAudit.lean) | 126 | [Extended types at that release](https://github.com/geek312/erdos-287-archive/blob/4dd4d569d12409b10bc5b7b3a6288125bd1fd2f9/audit/ExtendedTypes.txt) |
| [Appendix A.3](../audit/ParityAudit.lean) | 5 | [Parity types](../audit/ParityTypes.txt) |

The combined logical dependencies were `propext`, `Classical.choice` and `Quot.sound`. The original two signatures agreed byte for byte with the first release. The 133 declarations include intermediate results. [The statement guide](COVERAGE.md) indicates where external hypotheses remain. The checks below document the earlier snapshot. In particular, `tools/replay.py` retains its historical scope. Use [the new check](../tools/check_paper.py) to cover the extended proofs.

## Initial companion release · 29 December 2026

The [statement guide](COVERAGE.md) links the numbered results in the paper to their Lean statements and records the additional hypotheses. [Selected output](../evidence/final-checks.txt) lists the checks for this release.

* **Direct statements.** On Lean 4.33.1 we built `Paper287` with an empty project object directory and the pinned dependency cache. We corrected the section reference in a comment in `Paper287/Finite.lean`, rebuilt the affected modules and repeated the checks. The two printed declarations and their axiom reports agree byte for byte with [the archived output](../audit/Paper287Types.txt). The kernel replay of `Paper287.Finite` passed.
* **Related results.** Using existing project objects for the historical build, we checked 13 inventories with 1,334 entries and replayed nine modules, including both ladder endpoints. The two independent window programs passed. Source regeneration agreed for the 2,362-row extension. The per-block kernel checks are from the earlier audit below.
* **Independent bound.** With Lean 4.35.0 we recompiled and replayed `Bridge287.Common`, `Bridge287.Application`, `Ladder287.LongSound`, `Ladder287.LongChain`, `Ladder287.LongCuts` and `Ladder287.Application3011`. Both type and axiom reports matched. We checked the external source pin, 161 generated bridge sources, 153 ladder transformations and interval overlaps in both chains (4,172 and 2,362 rows). We used cached dependencies for the other upstream and certificate modules. The overlap test alone does not certify primality.
* **Numerics.** We reran the four archived calculations and compared the results to the final TeX. This includes 122 entries across Tables 1–2 and §5.4, plus the separate comparisons in Table 3, the enclosure (A.3) and two sign brackets. See [the numerical guide](NUMERICS.md) for the difference between rounded examples and certified signs.

## Earlier snapshot · 27 December 2026

The release is a curated source snapshot through Scheme 24. The historical roots retain their imports. The paper target, its two probes, numerical reconstructions, release tests and guides are additions. Three obsolete machine-specific comments in Scheme 20 were removed. The manuscript and referee reports are excluded.

### Lean 4.33.1

| Check | What was done |
| --- | --- |
| Direct paper target | Built in an empty project object directory with the pinned dependency cache. Five project modules were built. The signatures matched byte for byte and `leanchecker` replayed `Paper287.Finite`. |
| Historical targets | Lake succeeded with existing dependency and project caches, including separate Scheme 24 targets and additional gap, entropy and Scheme 14 targets. The default build reported 10,091 jobs including dependencies. These are overlapping build graphs. The historical code emits warnings. |
| [Signature checks and kernel replays](../evidence/lean433.txt) | Compared 13 inventories containing 1,334 entries against the stored Lean output. Replayed nine selected modules, including the two ladder endpoints. An entry can be a definition or an implication with hypotheses. It is not a count of independent proofs. |
| [Interval checks](../evidence/windows.txt) | Recomputed eight Scheme 16 and three Scheme 17 windows with the two independent Python checkers. |
| [Ladder](../verification/ladder/README.md) | Regenerated expected source strings from 2,362 rows, checking 148 blocks and the chain. Reused previously compiled objects for the endpoint replays. The full per-block kernel pass is historical. |

The ordinary replay without `--ladder` covers 12 inventories, 1,330 entries and seven module replays. The [recorded ladder audit](../verification/ladder/LadderAudit.json) belongs to an earlier root import list. Its archived hash for `Erdos287.lean` differs from the current file. Keep the original audit as provenance. Use the [full ladder procedure](../verification/ladder/README.md) to generate a fresh record for a new build.

### Independent Lean 4.35.0 check

The [summary](../evidence/classical.json) records a regression against [the pinned 145-group project](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef). The three type files agreed on 455 entries in total, with seven matching upstream axiom reports. A new kernel pass covered two bridge modules, four ladder modules and 21 quantity modules. Another 159 bridge and 149 ladder modules were compared with prior replay records. That comparison is weaker than a fresh kernel pass. The source hashes in the earlier bridge records also reflect the older root. The generated bridge sources matched.

The [full procedures](../verification/classical/README.md) require a separate upstream checkout. No cross-version object reuse is supported. The printed axiom lists for the audited paper results and classical conclusions contain only `propext`, `Quot.sound` and `Classical.choice`. This describes logical dependencies of those statements. It says nothing about omitted analytic steps in a manuscript.

### Independent numerical work

[The numerical guide](NUMERICS.md) specifies the assumptions and tolerances. The checks passed for eight dimer rows, six sieve rows, four example cofactor sets and five integer sign tests. Only the last group encloses the model integrals with outward rounding. For the full mathematical boundary see [coverage](COVERAGE.md).
