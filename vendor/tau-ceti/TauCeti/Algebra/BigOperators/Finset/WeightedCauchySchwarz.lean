/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

namespace Finset

theorem sum_sum_mul_mul_le_of_symm {ι : Type*} (s : Finset ι) (x : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) (hsymm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) :
    ∑ i ∈ s, ∑ j ∈ s, x i * x j * K i j ≤ ∑ i ∈ s, x i ^ 2 * ∑ j ∈ s, K i j := by
  have h : 2 * ∑ i ∈ s, ∑ j ∈ s, x i * x j * K i j ≤
      ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 * K i j + x j ^ 2 * K j i) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [← hsymm i hi j hj]
    nlinarith [mul_nonneg (sq_nonneg (x i - x j)) (hK i hi j hj)]
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j ↦ x j ^ 2 * K j i)] at h
  simp only [mul_sum]
  linarith

end Finset
