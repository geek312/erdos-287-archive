import verification.Scheme13LogPacking

/-! Logarithmic density zero, uniformly in the left endpoint. -/
namespace Erdos287.Scheme13LogDensity
open Filter Real Finset Scheme13LogPacking Scheme13BandTransfer Scheme13MassBands
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1650000
variable {P : ℕ → Prop} {D ε : ℝ}

def mass (P : ℕ → Prop) (X Y : ℕ) :=
  ∑ n ∈ Icc X Y with P n, (1:ℝ)/n

def Sparse (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 1 ≤ X → X ≤ Y →
    mass P X Y ≤ C + ε*(log Y - log X)

def ZeroDensity (P : ℕ → Prop) :=
  Tendsto (fun X : ℕ => mass P 1 X / log X) atTop (𝓝 0)

theorem sparse (p : Separate P D) (d : 0 < D) : Sparse P := by
  intro ε e
  let r := 1+1/D
  let R := r + exp (r/ε)
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have rp := zero_lt_one.trans hr
  have u : r < R := lt_add_of_pos_right _ (exp_pos _)
  have q : r ≤ ε*log R := by
    rw [mul_comm,← div_le_iff₀ e,le_log_iff_exp_le (rp.trans u)]
    exact le_add_of_nonneg_left rp.le
  obtain ⟨Z,z⟩ := p r R (by unfold r; linarith) u
  refine ⟨Z+r,by positivity,fun X Y hx hxy => ?_⟩
  let S := (Icc X Y).filter P
  have xp : 0 < (X:ℝ) := by exact_mod_cast hx
  have v : ∀ j ∈ S, X ≤ j ∧ j ≤ Y := fun _ hj => mem_Icc.mp (mem_filter.mp hj).1
  have mid := block (S.filter (· < Z)) (Nat.cast_nonneg (α:=ℝ) Z)
    (show 0 < ((1:ℕ):ℝ) by norm_num)
    (fun j hj => hx.trans (v j (mem_filter.mp hj).1).1)
    (fun j hj => by rw [Nat.cast_one,mul_one]; exact_mod_cast (mem_filter.mp hj).2.le)
  have tail := grouped (S.filter (fun n => ¬ n < Z)) hr (rp.trans u) e q z
    (fun j hj => ⟨not_lt.mp (mem_filter.mp hj).2,(mem_filter.mp (mem_filter.mp hj).1).2⟩)
    xp (show (X:ℝ) ≤ (Y:ℝ) by exact_mod_cast hxy)
    (fun j hj => by exact_mod_cast v j (mem_filter.mp hj).1)
  change (∑ n ∈ S, (1:ℝ)/n) ≤ _
  rw [← sum_filter_add_sum_filter_not S (· < Z)]
  linarith only [mid,tail]

theorem zero (s : Sparse P) : ZeroDensity P := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨C,c,f⟩ := s (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop 1,(tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (2*C/ε))] with X hx ht
  change 2*C/ε < log X at ht
  have xp : 0 < log X := lt_trans (by positivity) ht
  have v := f 1 X le_rfl hx
  rw [Nat.cast_one,log_one,sub_zero] at v
  have mp : 0 ≤ mass P 1 X := sum_nonneg (fun _ _ => by positivity)
  change dist (mass P 1 X/log X) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg mp xp.le),div_lt_iff₀ xp]
  linarith only [v,(div_lt_iff₀ h).mp ht]

theorem uniform_denominators : Sparse Denominator :=
  sparse Scheme13Quantiles.unconditional_membership.1 (by norm_num)

theorem logarithmic_density_zero : ZeroDensity Denominator := zero uniform_denominators

end
end Erdos287.Scheme13LogDensity
