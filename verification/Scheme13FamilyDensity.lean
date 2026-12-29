import verification.Scheme13FamilyLimits

/-! Packing and the two lower envelopes at an arbitrary reachable cut. -/
namespace Erdos287.Scheme13FamilyDensity
open Filter Finset Real Scheme13ParameterLimit Scheme13FamilyLimits Scheme11Isolation
noncomputable section
set_option maxHeartbeats 1200000
variable {B θ α : ℝ}

theorem density (f : Reach B) (bp : 0 < B) (hu : exp 1*B ≤ 1) :
    lowerDensity (exp 1*B) := by
  intro ε he
  let a := min (ε/4) (exp 1*B/4)
  let b := exp 1*B-a
  have ha : 0 < a := by dsimp [a]; positivity
  have ae : a ≤ exp 1*B/4 := min_le_right ..
  have asmall : a ≤ ε/4 := min_le_left ..
  have hab : a < b := by dsimp [b]; linarith
  have bl := ha.trans hab
  have hb : b < 1 := by dsimp [b]; linarith
  have ratio : 1/(exp 1*B) < 1/b :=
    one_div_lt_one_div_of_lt bl (by dsimp [b]; linarith)
  have iso := Scheme13FamilyLimits.full_family f bp hu ratio (1/a)
  have den := packing ha hab hb iso
  have low : b-a ≤ (b-a)/(1-a) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-a)]
    nlinarith
  filter_upwards [den (ε/2) (by positivity)] with X hX
  dsimp [b] at low hX
  linarith only [low,asmall,hX]

def countCut (B : ℝ) := 1/2-B+exp 2*B^2/2

theorem lower (f : Reach B) (bl : 1/3 ≤ B) (hu : exp 1*B ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ hA : IsExceptionalSet A,
      A.max' hA.nonempty = M →
      (B-ε)*M < A.min' hA.nonempty ∧ (countCut B-ε)*M < A.card := by
  let t := min (ε/4) (1/12)
  have tp : 0 < t := by dsimp [t]; positivity
  have te : t ≤ ε/4 := min_le_left _ _
  have tu : t ≤ 1/12 := min_le_right _ _
  let c := B-t
  have ca : 1/4 ≤ c := by dsimp [c]; linarith
  have cb : c < B := by dsimp [c]; linarith
  have cp : 0 < c := by linarith
  have lo : 4 < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hi : exp 2 * B < 3 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add,mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos 1).le hu)
      (by linarith [exp_one_lt_d9])
  have hc : 1 ≤ exp 2 * c := by nlinarith
  have improve : countCut B - ε ≤ 1/2 - c + exp 2*c^2/2 := by
    dsimp [c,countCut]
    linarith only [hε,te,tp,mul_lt_mul_of_pos_right hi tp,
      mul_nonneg (exp_pos 2).le (sq_nonneg t)]
  filter_upwards [Scheme13FamilyLimits.first_lower f cp cb] with M h A ha eq
  have h₁ := h A ha eq
  have h₂ := Scheme9Isolation.arity_of_minimum ha hc (by rw [eq]; exact h₁.le)
  rw [eq] at h₂
  exact ⟨(mul_le_mul_of_nonneg_right (show B-ε ≤ c by dsimp [c]; linarith)
    (Nat.cast_nonneg M)).trans_lt (by linarith), (mul_le_mul_of_nonneg_right improve
      (Nat.cast_nonneg M)).trans_lt h₂⟩

theorem range_of_level (hl : 1/2 ≤ θ) (hu : θ ≤ Critical) :
    1/3 ≤ reach θ ∧ exp 1 * reach θ ≤ 1 := by
  have b := (le_div_iff₀ (by positivity : 0 < 1+exp 1)).mp hu
  have h : 0 < 2 - θ := by nlinarith [exp_pos 1]
  unfold reach
  rw [le_div_iff₀ h,← mul_div_assoc,div_le_iff₀ h]
  constructor <;> linarith

theorem density_of_family (hl : 1/2 ≤ θ) (hu : θ ≤ Critical) (hp : 0 < α) (ha : α ≤ 1)
    (f : Family θ α) : lowerDensity (exp 1*reach θ) := by
  obtain ⟨lo,hi⟩ := range_of_level hl hu
  have h : θ ≤ 1 := by
    have b := (le_div_iff₀ (by positivity : 0 < 1+exp 1)).mp hu
    nlinarith [exp_one_gt_d9]
  exact density (of_family (by linarith) h hp ha f) (by linarith) hi

end
end Erdos287.Scheme13FamilyDensity
