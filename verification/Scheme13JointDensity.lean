import verification.Scheme13JointBounds

/-! An excluded integer may be tested separately or simultaneously as
minimum, cardinality and maximum. The latter bound saves a full copy
of the individual upper density. -/
namespace Erdos287.Scheme13JointDensity
open Filter Real Finset Scheme13IntervalIsolation Scheme13Coordinates
open Scheme13Fusion Scheme13JointBounds Scheme13FamilyLimits Scheme13ParameterLimit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000

def excluded (P : ℕ → Prop) (X : ℕ) := (Icc 1 X).filter (fun n => ¬ P n)

def Lower (P : ℕ → Prop) (d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, d-ε ≤ ((excluded P X).card:ℝ)/X

def Laws (d : ℝ) :=
  Lower ExceptionalMin d ∧ Lower ExceptionalArity d ∧ Lower ExceptionalMax d ∧
  Lower Scheme13JointBounds.Any (2*d-1)

variable {P : ℕ → Prop} {B D θ ε : ℝ}

theorem complement {X : ℕ} (hx : 0 < (X:ℝ))
    (h : size P X ≤ (1-D+ε)*X) : D-ε ≤ ((excluded P X).card:ℝ)/X := by
  have eq : size P X + ((excluded P X).card:ℝ) = X := by
    unfold size occurs excluded
    rw [← Nat.cast_add,card_filter_add_card_filter_not,Nat.card_Icc]
    simp
  rw [le_div_iff₀ hx]
  linarith

theorem estimate (f : Reach B) (bl : 1/3 ≤ B) (hu : exp 1*B ≤ 1)
    (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      exp 1*B-ε ≤ ((excluded ExceptionalMin X).card:ℝ)/X ∧
      exp 1*B-ε ≤ ((excluded ExceptionalArity X).card:ℝ)/X ∧
      exp 1*B-ε ≤ ((excluded ExceptionalMax X).card:ℝ)/X ∧
      2*(exp 1*B)-1-ε ≤ ((excluded Scheme13JointBounds.Any X).card:ℝ)/X := by
  let a := min (ε/20) (1/12)
  let b := exp 1*B-a
  have bp : 0 < B := by linarith
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ 1/12 := min_le_right _ _
  have h₂ : a ≤ ε/20 := min_le_left _ _
  have hb : 1/2 ≤ b := by
    unfold b; linarith [mul_le_mul_of_nonneg_left bl (exp_pos 1).le,exp_one_gt_d9]
  have ub : b ≤ 1 := by unfold b; linarith
  have ab : a < b := by linarith
  have p := ha.trans ab
  have sep := joint f bp
    (one_div_lt_one_div_of_lt p (show b < exp 1*B by unfold b; linarith))
    (one_div_lt_one_div_of_lt ha ab)
  obtain ⟨Z,cut⟩ := cut_values ha ab sep
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (6*((Z:ℝ)+1)/ε)),eventually_gt_atTop 0] with X hx hp
  have xp : 0 < (X:ℝ) := by exact_mod_cast hp
  have z := (div_le_iff₀ hε).mp hx
  obtain ⟨Y,hY,hX,u,v,w⟩ := cut X
  obtain ⟨m,n,k,t⟩ := bounds ha.le hb ub hY hX u v w
  have l := mul_le_mul_of_nonneg_right h₂ xp.le
  have c : (Z:ℝ)+1+(1-b+3*a)*X ≤ (1-exp 1*B+ε)*X := by
    unfold b; linarith only [z,l,mul_pos hε xp,Nat.cast_nonneg (α:=ℝ) Z]
  refine ⟨complement xp (m.trans c),complement xp (n.trans c),complement xp (k.trans c),
    complement xp (t.trans ?_)⟩
  unfold b; linarith only [z,l,mul_pos hε xp]

theorem laws (f : Reach B) (bl : 1/3 ≤ B) (hu : exp 1*B ≤ 1) : Laws (exp 1*B) :=
  ⟨fun _ h => (estimate f bl hu h).mono (fun _ v => v.1),
   fun _ h => (estimate f bl hu h).mono (fun _ v => v.2.1),
   fun _ h => (estimate f bl hu h).mono (fun _ v => v.2.2.1),
   fun _ h => (estimate f bl hu h).mono (fun _ v => v.2.2.2)⟩

theorem unconditional : Laws (exp 1/3) := by
  rw [div_eq_mul_one_div]
  exact laws (fun _ p u => Scheme13Near.equal_spacing p u) le_rfl
    (by linarith [exp_one_lt_d9])

theorem joint_exclusion :
    Lower (fun n => ExceptionalMax n ∨ ExceptionalMin n ∨ ExceptionalArity n)
      (2*(exp 1/3)-1) := unconditional.2.2.2

theorem from_level (hl : 1/2 ≤ θ) (hu : θ ≤ Critical)
    (f : Scheme13VariableLevel.Available θ) : Laws (exp 1*reach θ) := by
  obtain ⟨lo,hi⟩ := Scheme13FamilyDensity.range_of_level hl hu
  have h : θ ≤ 1 := hu.trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith [exp_one_gt_d9]))
  exact laws (Scheme13VariableLevel.reach_of_available (by linarith) h f) lo hi

theorem at_threshold (f : Scheme13VariableLevel.Available Critical) : Laws 1 := by
  have h := from_level (θ := Critical) ((le_div_iff₀ (by positivity : 0 < 1+exp 1)).mpr
    (by linarith [exp_one_lt_d9])) le_rfl f
  rw [Scheme13AtThreshold.value, mul_one_div, div_self (exp_pos 1).ne'] at h
  exact h

end
end Erdos287.Scheme13JointDensity
