import verification.Scheme13MassBands

/-! The density loss for an interval of reciprocal mass of width w is
exactly a factor exp(-w) in this argument. In particular the full
interval controls the union of all possible denominators. -/
namespace Erdos287.Scheme13Quantiles
open Real Scheme13FamilyLimits Scheme13JointDensity Scheme13BandTransfer Scheme13MassBands
noncomputable section
set_option maxHeartbeats 1250000

variable {B p q : ℝ}

theorem mass_window (f : Reach B) (bp : 0 < B) (du : exp 1*B ≤ 1) (pq : p ≤ q) :
    Separate (Hit p q) (exp (1+p-q)*B) ∧ Lower (Hit p q) (exp (1+p-q)*B) := by
  have g := transfer f bp du (exp_pos (1-q)) (exp_le_exp.mpr (by linarith)) (band pq)
  rw [show exp 1*B*exp (1-q)/exp (1-p) = exp (1+p-q)*B by
    rw [div_eq_iff (exp_pos _).ne',mul_right_comm (exp 1),mul_right_comm (exp (1+p-q)),
      ← exp_add,← exp_add]
    ring_nf] at g
  exact g

theorem unconditional (pq : p ≤ q) :
    Separate (Hit p q) (exp (1+p-q)/3) ∧ Lower (Hit p q) (exp (1+p-q)/3) := by
  rw [div_eq_mul_one_div]
  exact mass_window (fun _ v w => Scheme13Near.equal_spacing v w) (by norm_num)
    (by linarith [exp_one_lt_d9]) pq

theorem quantile (p : ℝ) :
    Separate (Hit p p) (exp 1/3) ∧ Lower (Hit p p) (exp 1/3) := by
  simpa using unconditional (le_refl p)

theorem all_denominators (f : Reach B) (bp : 0 < B) (du : exp 1*B ≤ 1) :
    Separate Denominator B ∧ Lower Denominator B := by
  simpa [full] using mass_window f bp du (show (0:ℝ) ≤ 1 by norm_num)

theorem unconditional_membership :
    Separate Denominator (1/3) ∧ Lower Denominator (1/3) :=
  all_denominators (fun _ v w => Scheme13Near.equal_spacing v w) (by norm_num)
    (by linarith [exp_one_lt_d9])

theorem membership_isolation {r R : ℝ} (hr : 3 < r) (hu : r < R) :
    Scheme13Coordinates.Isolation Denominator r R :=
  unconditional_membership.1 r R (by norm_num; exact hr) hu

theorem absent_from_every_representation :
    Lower (fun n => ∃ A : Finset ℕ, IsExceptionalSet A ∧ n ∈ A) (1/3) :=
  unconditional_membership.2

theorem at_threshold (f : Scheme13VariableLevel.Available Scheme13ParameterLimit.Critical)
    (pq : p ≤ q) : Separate (Hit p q) (exp (p-q)) ∧ Lower (Hit p q) (exp (p-q)) := by
  have c := Scheme13VariableLevel.reach_of_available
    (show 0 < Scheme13ParameterLimit.Critical by unfold Scheme13ParameterLimit.Critical; positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith [exp_one_gt_d9])) f
  rw [Scheme13AtThreshold.value] at c
  have z := mass_window c (by positivity) (by rw [mul_one_div,div_self (exp_pos _).ne']) pq
  rw [mul_one_div,← exp_sub,show 1+p-q-1 = p-q by ring] at z
  exact z

end
end Erdos287.Scheme13Quantiles
