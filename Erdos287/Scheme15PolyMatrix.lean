import verification.Scheme13Slack

/-! The polynomial loss at every prescribed split. The matrix
decomposition is the exact integer identity in Scheme 13, with the
ceiling chosen minimally and no expansion of the large powers. -/
namespace Erdos287.Scheme15Poly
open Real Scheme13Decompose Scheme13Mertens Scheme13Packets Scheme13SignedLimit
noncomputable section
set_option maxHeartbeats 1000000

def Matrix (b δ t : ℝ) (J d : ℕ) : Prop :=
  J = ⌈b/t⌉₊ ∧ d=3*J+4 ∧
  ∀ N X : ℕ, 1≤(N:ℝ) → N≤X → 2≤(X:ℝ) → 1≤log X →
    1≤(N:ℝ)^t ∧ level b N*(N:ℝ)^t≤level (b+t) X ∧ level b N≤((N:ℝ)^t)^J ∧
    (Scheme13Limits.cut δ N:ℝ)^2 ≤ level (2*δ+t) X ∧
    budget J (level (b+t) X) ≤ 10^d*(log X)^d ∧
    ∀ P K : ℕ, 2≤level b N →
      EverySplit (level (b+t) X)
        (fun n => aggregate (upperCut P N b) K n / budget J (level (b+t) X))

theorem matrix {b δ t : ℝ} {J d : ℕ}
    (hb : 0<b) (hd : 0<δ) (ht : 0<t) (one : b+t≤1)
    (lo : ((J:ℝ)-1)*t < b) (hi : b ≤ (J:ℝ)*t) (deg : d=3*J+4) :
    Matrix b δ t J d := by
  have sl : b < b+t := by linarith
  have jt : b ≤ (b+t-b)*(J:ℝ) := by linarith
  have ce : J = ⌈b/t⌉₊ := by
    have upper : ⌈b/t⌉₊ ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr hi)
    have lower : (J:ℝ)-1 < (⌈b/t⌉₊:ℝ) :=
      ((lt_div_iff₀ ht).mpr lo).trans_le (Nat.le_ceil _)
    have low : J < ⌈b/t⌉₊+1 := by exact_mod_cast (sub_lt_iff_lt_add.mp lower)
    omega
  refine ⟨ce,deg,?_⟩
  intro N X hn nx hx hlog
  have lift := Scheme13Slack.level_lift hn nx hb sl jt
  rw [add_sub_cancel_left] at lift
  refine ⟨lift.1,lift.2.1,lift.2.2,Scheme13Slack.small_labels hn nx hd (by linarith),?_,?_⟩
  · rw [deg]
    have bx : level (b+t) X ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤X) one).trans_eq (rpow_one _)
    exact Scheme13Slack.budget_le _ hx hlog (by unfold level;positivity) bx
  intro P K h
  exact Scheme13Slack.split P K hn nx hb sl jt h

end
end Erdos287.Scheme15Poly
