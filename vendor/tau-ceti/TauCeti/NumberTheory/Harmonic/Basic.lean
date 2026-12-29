/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

namespace TauCeti

theorem cast_harmonic_eq_sum_range {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (harmonic n : K) = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : K)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Finset.sum_range_succ, ih]

end TauCeti
