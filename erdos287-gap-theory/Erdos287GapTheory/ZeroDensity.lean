import Erdos287GapTheory.FiniteReduction

namespace Erdos287GapTheory
open Finset Real

noncomputable def exceptionalMass (X : ℕ) : ℝ := by
  classical
  exact ∑ m ∈ (Icc 1 X).filter (· ∈ ExceptionalMaxima), (1 : ℝ) / m

theorem mass_le_of_tail {N : ℕ} (h : ∀ M ≥ N, M ∉ ExceptionalMaxima) (X : ℕ) :
    exceptionalMass X ≤ N := by
  classical
  let S := (Icc 1 X).filter (· ∈ ExceptionalMaxima)
  have hsub : S ⊆ range N := by
    intro m hm
    exact mem_range.mpr (lt_of_not_ge (fun hh => h m hh (mem_filter.mp hm).2))
  calc
    exceptionalMass X ≤ ∑ _m ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hm1) |>.trans (by simp)
    _ = S.card := by simp
    _ ≤ N := by exact_mod_cast (card_range N ▸ card_le_card hsub : S.card ≤ N)

theorem log_density_of_finite_reduction (h : FiniteReduction) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) : ∃ C > (0 : ℝ), ∀ X : ℕ, 16 ≤ X →
      exceptionalMass X ≤ C * Real.log X / (Real.log (Real.log X)) ^ η := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N+1, by positivity, ?_⟩
  intro X hX
  have hx : Real.exp 1 < (X : ℝ) := by
    have hx' : (16 : ℝ) ≤ X := by exact_mod_cast hX
    linarith [Real.exp_one_lt_d9]
  have hlog : 1 < Real.log X := (Real.lt_log_iff_exp_lt (by positivity)).mpr hx
  have hll := Real.log_pos hlog
  have hden := Real.rpow_pos_of_pos hll η
  have hle : Real.log (Real.log X) ^ η ≤ Real.log X := by
    by_cases hh : 1 ≤ Real.log (Real.log X)
    · exact (Real.rpow_le_rpow_of_exponent_le hh hη1.le).trans (by
        rw [Real.rpow_one]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log X)])
    · exact (Real.rpow_le_one hll.le (by linarith) hη.le).trans hlog.le
  apply (le_div_iff₀ hden).mpr
  calc
    exceptionalMass X * _ ≤ (N : ℝ) * _ := mul_le_mul_of_nonneg_right (mass_le_of_tail hN X) hden.le
    _ ≤ (N : ℝ) * Real.log X := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ _ := by nlinarith

theorem free_intervals_of_finite_reduction (h : FiniteReduction) :
    ∃ c > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ Y : ℝ, X ≤ Y ∧
      Y ≤ Y*(Real.log X)^c ∧ Y*(Real.log X)^c ≤ X*Real.log X ∧
      ∀ n : ℕ, Y ≤ n → (n : ℝ) ≤ Y*(Real.log X)^c →
        n ∉ ExceptionalMaxima ∪ ExceptionalLengths := by
  obtain ⟨N,hN⟩ := h
  refine ⟨1, zero_lt_one, max (N : ℝ) (Real.exp 1), ?_⟩
  intro X hx
  have hNX := (le_max_left (N : ℝ) _).trans hx
  have hex := (le_max_right (N : ℝ) _).trans hx
  have hX := (Real.exp_pos 1).trans_le hex
  have hlog := (Real.le_log_iff_exp_le hX).mpr hex
  refine ⟨X, le_rfl, ?_, by simp, ?_⟩
  · rw [Real.rpow_one]
    nlinarith
  · intro n hn _ he
    have hnN : N ≤ n := by exact_mod_cast hNX.trans hn
    rcases he with hm | ⟨M,hM⟩
    · exact hN n hnN hm
    · exact hN M (hnN.trans (exceptional_length_le_max hM)) ⟨n,hM⟩
end Erdos287GapTheory
