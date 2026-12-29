import verification.Scheme13MassLimit

/-! A natural-density criterion for finiteness. No infinitude assumption
is needed for logarithmic density zero. At the critical distribution
input the upper and lower bounds for the limsup agree. -/
namespace Erdos287.Scheme13Dichotomy
open Filter Real Finset Scheme13Oscillation Scheme13MassBands Scheme13QuadraticMass
open Scheme13FamilyLimits Scheme13Fusion Scheme13LogDensity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1700000
variable {p q B : ℝ}

def HasDensity (P : ℕ → Prop) := ∃ d : ℝ, Tendsto (fraction P) atTop (𝓝 d)

theorem bounds (f : Reach B) (bp : 0 < B) (du : exp 1*B ≤ 1)
    (e : {M : ℕ | ExceptionalMax M}.Infinite) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    lower (Hit p q) = 0 ∧ gain (exp 1*B) (exp (p-q)) ≤ upper (Hit p q) ∧
    upper (Hit p q) ≤ 1-exp 1*B*exp (p-q) := by
  obtain ⟨s,l⟩ := Scheme13Quantiles.mass_window f bp du pq
  have g := from_excluded l
  rw [show 1+p-q = 1+(p-q) by ring,exp_add,mul_right_comm] at g
  exact ⟨Scheme13Oscillation.zero s (by positivity),
    Scheme13MassLimit.peaks f bp du e hp pq hq,g⟩

theorem unconditional (e : {M : ℕ | ExceptionalMax M}.Infinite)
    (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    lower (Hit p q) = 0 ∧ gain (exp 1/3) (exp (p-q)) ≤ upper (Hit p q) ∧
    upper (Hit p q) ≤ 1-(exp 1/3)*exp (p-q) := by
  rw [div_eq_mul_one_div]
  exact bounds (fun _ a b => Scheme13Near.equal_spacing a b) (by norm_num)
    (by linarith [exp_one_lt_d9]) e hp pq hq

theorem finite_density (e : {M : ℕ | ExceptionalMax M}.Finite) (p q : ℝ) :
    Tendsto (fraction (Hit p q)) atTop (𝓝 0) := by
  obtain ⟨Z,b⟩ := e.bddAbove
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((Z:ℝ)/ε))] with X hx
  have xp : 0 < (X:ℝ) := lt_of_le_of_lt (by positivity) hx
  have inc : occurs (Hit p q) X ⊆ Icc 1 Z := by
    intro n hn
    obtain ⟨v,A,t,ha,_⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp v).1,(A.le_max' _ ha).trans (b ⟨A,t,rfl⟩)⟩
  have u : (occurs (Hit p q) X).card ≤ Z := by
    simpa [Nat.card_Icc] using card_le_card inc
  unfold fraction
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ xp]
  apply lt_of_le_of_lt (by exact_mod_cast u : ((occurs (Hit p q) X).card:ℝ) ≤ Z)
  linarith only [(div_lt_iff₀ h).mp hx]

theorem density_iff (hp : 0 ≤ p) (pq : p < q) (hq : q ≤ 1) :
    HasDensity (Hit p q) ↔ {M : ℕ | ExceptionalMax M}.Finite := by
  refine ⟨?_,fun t => ⟨0,finite_density t p q⟩⟩
  rintro ⟨d,t⟩
  by_contra e
  obtain ⟨l,u,_⟩ := unconditional e hp pq.le hq
  have a : lower (Hit p q) = d := t.liminf_eq
  have b : upper (Hit p q) = d := t.limsup_eq
  have g := positive (sub_pos.mpr pq) (exp 1/3)
  rw [neg_sub] at g
  linarith

theorem denominator_criterion :
    HasDensity Denominator ↔ {M : ℕ | ExceptionalMax M}.Finite := by
  rw [← full]
  exact density_iff le_rfl zero_lt_one le_rfl

theorem spectrum (e : {M : ℕ | ExceptionalMax M}.Infinite) :
    ZeroDensity Denominator ∧ lower Denominator = 0 ∧
    1/6+exp 2/18 ≤ upper Denominator ∧ upper Denominator ≤ 2/3 := by
  obtain ⟨l,u,v⟩ := unconditional e le_rfl (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  rw [full] at l u v
  rw [zero_sub,div_eq_mul_one_div,original le_rfl, Scheme13FamilyDensity.countCut] at u
  rw [zero_sub,exp_neg] at v
  refine ⟨logarithmic_density_zero,l,by linarith only [u],v.trans ?_⟩
  exact le_of_eq (by field_simp; ring)

theorem at_threshold (f : Scheme13VariableLevel.Available Scheme13ParameterLimit.Critical)
    (e : {M : ℕ | ExceptionalMax M}.Infinite) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    lower (Hit p q) = 0 ∧ upper (Hit p q) = 1-exp (p-q) := by
  have c := Scheme13VariableLevel.reach_of_available
    (show 0 < Scheme13ParameterLimit.Critical by unfold Scheme13ParameterLimit.Critical; positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith [exp_one_gt_d9])) f
  rw [Scheme13AtThreshold.value] at c
  have z := bounds c (by positivity) (by rw [mul_one_div,div_self (exp_pos _).ne']) e hp pq hq
  rw [mul_one_div,div_self (exp_pos 1).ne',one_mul,
    endpoint (exp_le_one_iff.mpr (by linarith : p-q ≤ 0))] at z
  exact ⟨z.1,le_antisymm z.2.2 z.2.1⟩

end
end Erdos287.Scheme13Dichotomy
