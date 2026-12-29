/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib
import TauCeti.Algebra.BigOperators.Intervals

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

namespace TauCeti

theorem norm_sum_smul_le_sum_norm_mul {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {s : Finset ι}
    {a : ι → A} {u : ι → E} {C : ℝ} (hu : ∀ i ∈ s, ‖u i‖ ≤ C) :
    ‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C := by
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le s fun i hi ↦
    (norm_smul_le (a i) (u i)).trans (mul_le_mul_of_nonneg_left (hu i hi) (norm_nonneg (a i)))

section SummationByParts

open Finset

theorem norm_sum_range_smul_le_of_bounded_prefix {R E : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] {a : ℕ → E} {w : ℕ → R}
    {B : ℝ} {n : ℕ} (ha : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤ B) :
    ‖∑ i ∈ range n, w i • a i‖ ≤
      B * (‖w (n - 1)‖ + ∑ i ∈ range (n - 1), ‖w (i + 1) - w i‖) := by
  rw [sum_range_by_parts, mul_add, mul_comm B ‖w (n - 1)‖, mul_comm B (∑ _ ∈ _, _)]
  refine norm_sub_le_of_le ((norm_smul_le _ _).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (ha n le_rfl) (norm_nonneg _)
  · exact norm_sum_smul_le_sum_norm_mul fun i hi ↦ ha (i + 1) (by
      have hi' := mem_range.mp hi
      lia)

end SummationByParts

end TauCeti
