import Erdos287.Scheme13Far

/-! A family of compact ratio exclusions gives the limiting density bound. -/
namespace Erdos287.Scheme13ExpThird
open Finset Real Filter Scheme11Isolation
noncomputable section

theorem full_family (r : ℝ) (hr : 3/exp 1 < r) (R : ℝ) (_hR : r < R) :
    isolation r R := by
  obtain ⟨Z,h⟩ := eventually_atTop.mp ((Scheme13Near.near hr).and (Scheme13Far.far R))
  refine ⟨Z,fun X hx Y lo hi => ?_⟩
  rcases le_total (Y:ℝ) (2*X) with hsmall|hlarge
  · exact (h X hx).1 Y lo hsmall
  · exact (h X hx).2 Y hlarge hi

theorem unconditional_lower_density_exp_third :
    Scheme11Isolation.lowerDensity (Real.exp 1 / 3) :=
  density_exp_third full_family

theorem unconditional_asymptotic_lower_bounds (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ hA : IsExceptionalSet A,
      A.max' hA.nonempty = M →
      (1/3 - ε) * M < A.min' hA.nonempty ∧
      (1/6 + Real.exp 2 / 18 - ε) * M < A.card := by
  let t := min (ε/4) (1/12)
  have tp : 0 < t := by dsimp [t]; positivity
  have te : t ≤ ε/4 := min_le_left _ _
  have tu : t ≤ 1/12 := min_le_right _ _
  let c := 1/3-t
  have ca : 1/4 ≤ c := by dsimp [c]; linarith
  have cb : c < 1/3 := by dsimp [c]; linarith
  have cp : 0 < c := by linarith
  have lo : 4 < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hi : exp 2 < 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  have hc : 1 ≤ exp 2 * c := by nlinarith
  have improve : 1/6 + exp 2/18 - ε ≤ 1/2 - c + exp 2*c^2/2 := by
    dsimp [c]
    linarith only [hε,te,mul_lt_mul_of_pos_right hi tp,
      mul_nonneg (exp_pos 2).le (sq_nonneg t)]
  filter_upwards [Scheme13Near.first_lower cp cb] with M h A ha eq
  have h₁ := h A ha eq
  have h₂ := Scheme9Isolation.arity_of_minimum ha hc (by rw [eq]; exact h₁.le)
  rw [eq] at h₂
  exact ⟨(mul_le_mul_of_nonneg_right (show 1/3-ε ≤ c by dsimp [c]; linarith)
    (Nat.cast_nonneg M)).trans_lt (by linarith), (mul_le_mul_of_nonneg_right improve
      (Nat.cast_nonneg M)).trans_lt h₂⟩

end
end Erdos287.Scheme13ExpThird
