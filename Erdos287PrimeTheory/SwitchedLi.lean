import Erdos287PrimeTheory.SwitchedRows
import Erdos287PrimeTheory.Sieve.SwitchedMass

/-! Exact clipped logarithmic-integral models for the switched prime rows. -/
open Filter Finset MeasureTheory
open scoped Topology Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

/-- Expected number in the odd residue class modulo four. The lower endpoint
also imposes the order of the two largest prime factors. -/
def clippedLiRow (N : ℕ) (v : ℕ × ℕ) : ℝ :=
  (∫ u in max (v.2:ℝ) ((N:ℝ)/((v.1:ℝ)*v.2))..(2*(N:ℝ))/((v.1:ℝ)*v.2),
    1/Real.log u)/2

def clippedLiMass (N : ℕ) : ℝ := ∑ v ∈ switchRows N, clippedLiRow N v

/-- The half-open real interval occurring in the Li term is exactly the one
that counts the third prime, including the possible diagonal t=s. -/
theorem switch_prime_row_real_interval {N j r s t : ℕ} (h : (r,s) ∈ switchRows N) :
    t ∈ switch_prime_row N j r s ↔
      t.Prime ∧ (t:ℝ) ∈ Set.Ico (max (s:ℝ) ((N:ℝ)/((r:ℝ)*s))) ((2*(N:ℝ))/((r:ℝ)*s)) ∧
        (r*s*t)%(4*j) = 2*j-1 := by
  obtain ⟨_,_,hr,_,hs,_⟩ := mem_switchRows.mp h
  have ha : 0 < (r:ℝ)*s := by exact_mod_cast Nat.mul_pos hr.pos hs.pos
  rw [mem_switch_prime_row h]
  simp only [Set.mem_Ico,max_le_iff,div_le_iff₀ ha,lt_div_iff₀ ha]
  rw [mul_comm (t:ℝ)]
  norm_cast
  tauto

/-- The full row lies strictly above the logarithmic singularity. The
triangle inequality r s² < 2N makes the clipped interval nonempty. -/
theorem clippedLiRow_endpoints {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ switchRows N) :
    1 < (N:ℝ)/((v.1:ℝ)*v.2) ∧
    max (v.2:ℝ) ((N:ℝ)/((v.1:ℝ)*v.2)) ≤ (2*(N:ℝ))/((v.1:ℝ)*v.2) := by
  obtain ⟨_,_,hr,_,hs,_,_,_,_,_,hsize⟩ := mem_switchRows.mp hv
  have h1 : 0 < (v.1:ℝ) := by exact_mod_cast hr.pos
  have h2 : 2 ≤ (v.2:ℝ) := by exact_mod_cast hs.two_le
  have ha : 0 < (v.1:ℝ)*v.2 := mul_pos h1 (by linarith)
  have h : (v.1:ℝ)*v.2^2 < 2*N := by exact_mod_cast hsize
  have bound : (v.2:ℝ) < (2*(N:ℝ))/((v.1:ℝ)*v.2) := by
    apply (lt_div_iff₀ ha).mpr
    linarith only [h]
  have eqn : (2*(N:ℝ))/((v.1:ℝ)*v.2) = 2*((N:ℝ)/((v.1:ℝ)*v.2)) := by ring
  rw [eqn] at bound
  rw [eqn]
  refine ⟨by linarith,max_le (by linarith) ?_⟩
  linarith

theorem clippedLiRow_nonneg {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ switchRows N) :
    0 ≤ clippedLiRow N v := by
  obtain ⟨ha,hb⟩ := clippedLiRow_endpoints hv
  apply div_nonneg _ (by norm_num)
  apply intervalIntegral.integral_nonneg hb
  intro u hu
  exact div_nonneg (by norm_num) (Real.log_nonneg (ha.le.trans ((le_max_right ..).trans hu.1)))

theorem clippedLiMass_nonneg (N : ℕ) : 0 ≤ clippedLiMass N :=
  sum_nonneg fun _ hv => clippedLiRow_nonneg hv

/-- Dropping u ≥ s is valid for bounding the main mass; the principal
term in each distribution remainder continues to use its clipped endpoint. -/
theorem clippedLiRow_le_unclipped {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ switchRows N) :
    clippedLiRow N v ≤
    (∫ u in ((N:ℝ)/((v.1:ℝ)*v.2))..((2*(N:ℝ))/((v.1:ℝ)*v.2)), 1/Real.log u)/2 := by
  obtain ⟨ha,hb⟩ := clippedLiRow_endpoints hv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply intervalIntegral.integral_mono_interval (le_max_right ..) hb le_rfl
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ fun u hu => div_nonneg (by norm_num) (Real.log_nonneg (ha.le.trans hu.1.le))
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ((le_max_right ..).trans hb)]
    apply continuousOn_const.div
    · apply continuousOn_id.log
      exact fun u hu => (lt_of_lt_of_le (by linarith) hu.1).ne'
    · exact fun u hu => (Real.log_pos (ha.trans_le hu.1)).ne'

/-- The full Li majorant controls only the scalar mass. No comparison with the
unclipped rows is needed in the absolute progression remainders. -/
theorem eventually_clippedLiMass (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, clippedLiMass N*Real.log N/N ≤ switchedCoefficient/4+ε := by
  filter_upwards [eventually_switched_li_mass ε hε,eventually_switch_li_rows 1 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with N hm hp hn
  have h : clippedLiMass N ≤ (∑ v ∈ _root_.Chen.chenPairs (2*N), switchLiRow N v)/2 := calc
    _ ≤ ∑ v ∈ switchRows N, switchLiRow N v/2 := sum_le_sum fun _ hv => clippedLiRow_le_unclipped hv
    _ ≤ ∑ v ∈ _root_.Chen.chenPairs (2*N), switchLiRow N v/2 :=
      sum_le_sum_of_subset_of_nonneg (switchRows_subset_chenPairs N)
        (fun v hv _ => div_nonneg (hp v hv).1 (by norm_num))
    _ = _ := by rw [sum_div]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.log_nonneg (by exact_mod_cast hn))) (Nat.cast_nonneg N)).trans hm

end
end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.Chen.eventually_clippedLiMass
