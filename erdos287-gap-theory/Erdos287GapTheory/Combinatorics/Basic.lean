/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The definition of max_gap and the problem statement are adapted from
FormalConjectures/ErdosProblems/287.lean at d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af.
-/
import Mathlib

namespace Erdos287GapTheory

/-- Maximum gap between consecutive terms, with the upstream definition. -/
def max_gap (k : ℕ) (s : Fin k → ℕ) : ℕ :=
  Finset.sup Finset.univ (fun i : Fin (k - 1) =>
    s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)

/-- Exact arithmetic bridge for the modular obstruction arguments. -/
theorem sum_reciprocals_rat_iff_real {k : ℕ} (s : Fin k → ℕ) :
    (∑ i : Fin k, 1 / (s i : ℚ) = 1) ↔
      (∑ i : Fin k, 1 / (s i : ℝ) = 1) := by
  constructor
  · intro h
    have hc := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hc
  · intro h
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h

theorem max_gap_le_iff {k d : ℕ} (s : Fin k → ℕ) :
    max_gap k s ≤ d ↔
      ∀ i : Fin (k - 1),
        s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩ ≤ d := by
  simp [max_gap]

end Erdos287GapTheory
