/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Group.AddCircle.Trigonometric
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

noncomputable section

open Complex

open scoped Real

namespace TauCeti

def expTwoPiI (α : ℝ) : ℂ :=
  Complex.exp (2 * π * I * α)

theorem expTwoPiI_def (α : ℝ) : expTwoPiI α = Complex.exp (2 * π * I * α) := (rfl)

theorem expTwoPiI_eq_fourierChar (α : ℝ) : expTwoPiI α = (Real.fourierChar α : ℂ) := by
  rw [expTwoPiI_def, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

@[simp]
theorem expTwoPiI_zero : expTwoPiI 0 = 1 := by
  simp [expTwoPiI_def]

theorem expTwoPiI_add (α β : ℝ) : expTwoPiI (α + β) = expTwoPiI α * expTwoPiI β := by
  rw [expTwoPiI_def, expTwoPiI_def, expTwoPiI_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem norm_expTwoPiI (α : ℝ) : ‖expTwoPiI α‖ = 1 := by
  rw [expTwoPiI_eq_fourierChar, Circle.norm_coe]

@[simp]
theorem conj_expTwoPiI (α : ℝ) : (starRingEnd ℂ) (expTwoPiI α) = expTwoPiI (-α) := by
  rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem expTwoPiI_natCast_mul (n : ℕ) (α : ℝ) : expTwoPiI (n * α) = expTwoPiI α ^ n := by
  rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem expTwoPiI_eq_one_iff {α : ℝ} : expTwoPiI α = 1 ↔ ∃ m : ℤ, α = m := by
  rw [expTwoPiI_def]
  exact Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff α

@[simp]
theorem expTwoPiI_intCast (m : ℤ) : expTwoPiI m = 1 :=
  expTwoPiI_eq_one_iff.2 ⟨m, rfl⟩

@[simp]
theorem expTwoPiI_natCast (n : ℕ) : expTwoPiI n = 1 := by
  exact_mod_cast expTwoPiI_intCast n

@[simp]
theorem expTwoPiI_one : expTwoPiI 1 = 1 := by
  exact_mod_cast expTwoPiI_natCast 1

theorem norm_expTwoPiI_sub_one (α : ℝ) : ‖expTwoPiI α - 1‖ = 2 * |Real.sin (π * α)| := by
  rw [norm_sub_rev, expTwoPiI_def, Complex.norm_one_sub_exp_two_pi_mul_I_mul_ofReal, abs_mul,
    abs_two]

def distInt (α : ℝ) : ℝ :=
  |α - round α|

theorem distInt_def (α : ℝ) : distInt α = |α - round α| := (rfl)

theorem distInt_eq_norm (α : ℝ) : distInt α = ‖(α : UnitAddCircle)‖ :=
  UnitAddCircle.norm_eq.symm

theorem distInt_nonneg (α : ℝ) : 0 ≤ distInt α :=
  abs_nonneg _

theorem distInt_le_half (α : ℝ) : distInt α ≤ 1 / 2 :=
  abs_sub_round α

theorem distInt_le_abs_sub_intCast (α : ℝ) (m : ℤ) : distInt α ≤ |α - m| :=
  round_le α m

theorem distInt_eq_zero_iff {α : ℝ} : distInt α = 0 ↔ ∃ m : ℤ, α = m := by
  rw [distInt_def, abs_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨m, rfl⟩
  rw [round_intCast]

theorem expTwoPiI_eq_one_iff_distInt_eq_zero {α : ℝ} : expTwoPiI α = 1 ↔ distInt α = 0 := by
  rw [expTwoPiI_eq_one_iff, distInt_eq_zero_iff]

@[simp]
theorem distInt_neg (α : ℝ) : distInt (-α) = distInt α := by
  rw [distInt_eq_norm, distInt_eq_norm, AddCircle.coe_neg, norm_neg]

theorem distInt_le_abs (α : ℝ) : distInt α ≤ |α| := by
  simpa using distInt_le_abs_sub_intCast α 0

theorem distInt_add_le (α β : ℝ) : distInt (α + β) ≤ distInt α + distInt β := by
  simp only [distInt_eq_norm, AddCircle.coe_add]
  exact norm_add_le _ _

theorem one_div_le_distInt_intCast_div {q : ℕ} {k : ℤ} (hk : ¬(q : ℤ) ∣ k) :
    1 / (q : ℝ) ≤ distInt (k / q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using distInt_nonneg 0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set r := round ((k : ℝ) / q)
  have hne : k - q * r ≠ 0 := fun h ↦ hk ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((k - q * r : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  rw [distInt_def, show (k : ℝ) / q - r = ((k - q * r : ℤ) : ℝ) / q by
    push_cast; field_simp, abs_div, abs_of_pos hq']
  exact div_le_div_of_nonneg_right h1 hq'.le

theorem sum_expTwoPiI_eq (N : ℕ) {β : ℝ} (hβ : distInt β ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β) =
      expTwoPiI β * (expTwoPiI (N * β) - 1) / (expTwoPiI β - 1) := by
  have h1 : expTwoPiI β ≠ 1 := mt expTwoPiI_eq_one_iff_distInt_eq_zero.1 hβ
  simp_rw [expTwoPiI_natCast_mul]
  rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico h1 (by omega)]
  ring

theorem norm_sum_expTwoPiI_le_natCast (N : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ ≤ N :=
  (norm_sum_le _ _).trans (by simp)

theorem norm_sum_expTwoPiI_le_one_div (N : ℕ) {β : ℝ} (hβ : distInt β ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ ≤ 1 / (2 * distInt β) := by
  have hpos : 0 < 2 * distInt β := by
    have := distInt_nonneg β
    positivity
  have hsin : 2 * distInt β ≤ |Real.sin (π * β)| :=
    distInt_eq_norm β ▸ Real.two_mul_norm_unitAddCircle_le_abs_sin β
  have hden : 0 < ‖expTwoPiI β - 1‖ := by
    rw [norm_expTwoPiI_sub_one]
    linarith
  have hnum : ‖expTwoPiI (N * β) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_expTwoPiI, norm_one]; norm_num)
  rw [sum_expTwoPiI_eq N hβ]
  simp only [norm_div, norm_mul, norm_expTwoPiI, one_mul]
  rw [div_le_div_iff₀ hden hpos, one_mul, norm_expTwoPiI_sub_one β]
  calc ‖expTwoPiI (N * β) - 1‖ * (2 * distInt β) ≤ 2 * (2 * distInt β) := by gcongr
    _ ≤ 2 * |Real.sin (π * β)| := by gcongr

theorem norm_sum_expTwoPiI_le (N : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ ≤
      if distInt β = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distInt β)) := by
  split_ifs with hβ
  · exact norm_sum_expTwoPiI_le_natCast N β
  · exact le_min (norm_sum_expTwoPiI_le_natCast N β)
      (norm_sum_expTwoPiI_le_one_div N hβ)

theorem ite_min_inv_distInt_le_of_le {x Y Y' : ℝ} (h : Y ≤ Y') :
    (if distInt x = 0 then Y else min Y (distInt x)⁻¹) ≤
      if distInt x = 0 then Y' else min Y' (distInt x)⁻¹ := by
  split_ifs
  exacts [h, min_le_min_right _ h]

theorem norm_sum_Ioc_expTwoPiI_le (A B : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Ioc A B, expTwoPiI (m * β)‖ ≤
      if distInt β = 0 then ((B - A : ℕ) : ℝ)
      else min ((B - A : ℕ) : ℝ) (1 / (2 * distInt β)) := by
  have hI : Finset.Ioc A B = (Finset.Icc 1 (B - A)).map (addRightEmbedding A) := by
    rw [Finset.map_add_right_Icc]
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have h : ∑ m ∈ Finset.Ioc A B, expTwoPiI (m * β) =
      expTwoPiI (A * β) * ∑ k ∈ Finset.Icc 1 (B - A), expTwoPiI (k * β) := by
    rw [hI, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← expTwoPiI_add, addRightEmbedding_apply, Nat.cast_add, add_mul, add_comm]
  rw [h, norm_mul, norm_expTwoPiI, one_mul]
  exact norm_sum_expTwoPiI_le _ β

theorem ite_min_inv_distInt_nonneg {x Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ if distInt x = 0 then Y else min Y (distInt x)⁻¹ := by
  split_ifs
  exacts [hY, le_min hY (inv_nonneg.2 (distInt_nonneg x))]

theorem norm_sum_Ioc_expTwoPiI_le_ite_min_inv_distInt {A B : ℕ} {Y : ℝ}
    (hY : ((B - A : ℕ) : ℝ) ≤ Y) (β : ℝ) :
    ‖∑ m ∈ Finset.Ioc A B, expTwoPiI (m * β)‖ ≤
      if distInt β = 0 then Y else min Y (distInt β)⁻¹ := by
  refine (norm_sum_Ioc_expTwoPiI_le A B β).trans ?_
  split_ifs with h
  · exact hY
  · have hpos : 0 < distInt β := (distInt_nonneg β).lt_of_ne' h
    refine min_le_min hY ?_
    rw [one_div]
    exact inv_anti₀ hpos (by linarith)

theorem norm_sum_Ioc_log_smul_expTwoPiI_le {L : ℕ} {Y : ℝ} (hL : (L : ℝ) ≤ Y) (β : ℝ) :
    ‖∑ ℓ ∈ Finset.Ioc 0 L, Real.log ℓ • expTwoPiI (ℓ * β)‖ ≤
      2 * Real.log L * if distInt β = 0 then Y else min Y (distInt β)⁻¹ := by
  set B := if distInt β = 0 then Y else min Y (distInt β)⁻¹
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · simp
  have hprefix : ∀ k ≤ L, ‖∑ i ∈ Finset.range k, expTwoPiI ((i + 1 : ℕ) * β)‖ ≤ B :=
    fun k hk ↦ by
      have h := norm_sum_Ioc_expTwoPiI_le_ite_min_inv_distInt (A := 0) (B := k) (Y := Y)
        (by rw [Nat.sub_zero]; exact (Nat.cast_le.2 hk).trans hL) β
      rw [Finset.sum_Ioc_eq_sum_range, Nat.sub_zero] at h
      simpa only [zero_add, add_comm 1] using h
  have h := norm_sum_range_smul_le_of_bounded_prefix (w := fun i ↦ Real.log (i + 1 : ℕ))
    hprefix
  rw [Finset.sum_Ioc_eq_sum_range, Nat.sub_zero]
  simp only [zero_add, add_comm 1] at h ⊢
  -- The weights `log ℓ` increase, so their total variation telescopes to `log L`.
  have hvar : ∑ i ∈ Finset.range (L - 1),
      ‖Real.log ((i + 1 + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)‖ = Real.log L := by
    have := Finset.sum_range_sub (fun i ↦ Real.log ((i + 1 : ℕ) : ℝ)) (L - 1)
    simp only [Nat.sub_add_cancel hL0, zero_add, Nat.cast_one, Real.log_one, sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (sub_nonneg.2 ?_)
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  refine h.trans (le_of_eq ?_)
  rw [hvar, Nat.sub_add_cancel hL0, Real.norm_of_nonneg (Real.log_natCast_nonneg L)]
  ring

end TauCeti
