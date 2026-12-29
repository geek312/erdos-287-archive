/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

namespace Real

theorem norm_unitAddCircle_sub_le_abs_sub_round (a b : ℝ) :
    ‖((a - b : ℝ) : UnitAddCircle)‖ ≤ |(a - round a) - (b - round b)| := by
  have hcoe : ((a - b : ℝ) : UnitAddCircle) =
      (((a - round a) - (b - round b) : ℝ) : UnitAddCircle) := by
    have hsub : (a - round a) - (b - round b) = (a - b) + (round b - round a : ℤ) • (1 : ℝ) := by
      simp only [zsmul_eq_mul, mul_one, Int.cast_sub]; ring
    rw [hsub, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hcoe, UnitAddCircle.norm_eq]
  simpa using round_le ((a - round a) - (b - round b)) 0

end Real

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

end UnitAddTorus

namespace TauCeti

theorem card_filter_floor_norm_unitAddCircle_div_le_two {ι : Type*}
    {s : Finset ι} {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖)
    (c : ℝ) (m : ℕ) :
    (s.filter fun j ↦ ⌊‖((c - x j : ℝ) : UnitAddCircle)‖ / δ⌋₊ = m).card ≤ 2 := by
  classical
  let B : Finset ι :=
    s.filter fun j ↦ ⌊‖((c - x j : ℝ) : UnitAddCircle)‖ / δ⌋₊ = m
  let u : ι → ℝ := fun j ↦ (c - x j) - round (c - x j)
  have hbin : ∀ j ∈ B, (m : ℝ) * δ ≤ |u j| ∧ |u j| < ((m : ℝ) + 1) * δ := by
    intro j hj
    have hm : ⌊‖((c - x j : ℝ) : UnitAddCircle)‖ / δ⌋₊ = m := (Finset.mem_filter.mp hj).2
    rw [← UnitAddCircle.norm_eq (x := c - x j)]
    exact ⟨(le_div_iff₀ hδ).mp (hm ▸ Nat.floor_le (by positivity)),
      (div_lt_iff₀ hδ).mp (hm ▸ Nat.lt_floor_add_one _)⟩
  -- Split the radial shell `B` (`m * δ ≤ |u j| < (m + 1) * δ`) into its nonnegative (`0 ≤ u j`)
  -- and negative (`u j < 0`) halves. Two distinct indices in the same half satisfy
  -- `|u j₂ - u j₁| = |(|u j₂| - |u j₁|)| < δ`, contradicting `δ`-separation via
  -- `Real.norm_unitAddCircle_sub_le_abs_sub_round`.
  have hside : ∀ (P : ℝ → Prop) [DecidablePred P],
      (∀ r₁ r₂, P r₁ → P r₂ → |r₂ - r₁| = |(|r₂| - |r₁|)|) →
      (B.filter fun j ↦ P (u j)).card ≤ 1 := by
    intro P _ hP
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    by_contra hne
    rcases Finset.mem_filter.mp hj₁ with ⟨hj₁B, hP₁⟩
    rcases Finset.mem_filter.mp hj₂ with ⟨hj₂B, hP₂⟩
    have hb₁ := hbin j₁ hj₁B
    have hb₂ := hbin j₂ hj₂B
    have hlt : |u j₂ - u j₁| < δ := by
      rw [hP (u j₁) (u j₂) hP₁ hP₂, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hdiff := Real.norm_unitAddCircle_sub_le_abs_sub_round (c - x j₂) (c - x j₁)
    have hsub : (c - x j₂) - (c - x j₁) = x j₁ - x j₂ := by ring
    rw [hsub] at hdiff
    linarith [hsep j₁ (Finset.mem_filter.mp hj₁B).1 j₂ (Finset.mem_filter.mp hj₂B).1 hne]
  have hpos_card := hside (0 ≤ ·) fun r₁ r₂ h₁ h₂ ↦ by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
  have hneg_card := hside (¬ 0 ≤ ·) fun r₁ r₂ h₁ h₂ ↦ by
    rw [abs_of_neg (lt_of_not_ge h₁), abs_of_neg (lt_of_not_ge h₂), ← abs_neg (r₂ - r₁)]
    congr 1; ring
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun j ↦ 0 ≤ u j)
  dsimp only [B] at hpart hpos_card hneg_card
  omega

end TauCeti
