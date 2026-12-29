/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

open Real

namespace Complex

theorem exp_two_pi_mul_I_mul_eq_one_iff {z : ℂ} :
    cexp (2 * π * I * z) = 1 ↔ ∃ m : ℤ, z = m := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
    exact ⟨k, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hk)⟩
  · rw [hm, mul_comm (2 * π * I : ℂ), exp_int_mul_two_pi_mul_I]

theorem norm_one_sub_exp_two_pi_mul_I_mul_ofReal (y : ℝ) :
    ‖1 - cexp (2 * π * I * y)‖ = |2 * Real.sin (π * y)| := by
  -- Express the exponent as `I * ofReal (2 * π * y)` to match `norm_exp_I_mul_ofReal_sub_one`.
  have harg : (2 : ℂ) * π * I * y = I * ((2 * π * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, harg, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  ring_nf

theorem exp_two_pi_mul_I_mul_ofReal_eq_one_iff (x : ℝ) :
    cexp (2 * π * I * x) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [exp_two_pi_mul_I_mul_eq_one_iff (z := (x : ℂ))]
  exact_mod_cast Iff.rfl

end Complex
