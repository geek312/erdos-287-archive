import Erdos287PrimeTheory.Vendor.RoughNormalization
import Erdos287.Scheme12SignedModel
import Erdos287.Scheme13Limits

/-! Mertens in the presieved model. The correction remaining after removal
of the primes of P is retained until the outer limit. -/
namespace Erdos287.Scheme13Mertens
open Finset Filter Real Topology Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel Erdos287WeightNormalization Scheme12Calibration Scheme13Window Scheme13Limits
open scoped Classical
noncomputable section

def level (b : ℝ) (N : ℕ) := (N:ℝ)^b
def edge (b : ℝ) (N : ℕ) := cutoff (level b N)

theorem level_top {b : ℝ} (hb : 0 < b) : Tendsto (level b) atTop atTop :=
  (tendsto_rpow_atTop hb).comp castTop

theorem edge_eq (b : ℝ) (N : ℕ) : edge b N = cut (b/3) N := by
  unfold edge cutoff level cut
  rw [← rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]

theorem edge_top {b : ℝ} (hb : 0 < b) : Tendsto (edge b) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3⁻¹)).comp (level_top hb))

theorem edge_log {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N => log (edge b N) / log N) atTop (𝓝 (b/3)) := by
  have t := (tendsto_const_nhds (x:=b/3)).sub (logTop.const_div_atTop (log 2))
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1, (edge_top hb).eventually_ge_atTop 1] with N hn he
    have hn' : (1:ℝ) < N := by exact_mod_cast hn
    have he' : (1:ℝ) ≤ edge b N := by exact_mod_cast he
    have h := (cutoff_bounds (one_lt_rpow hn' hb)).1
    have h' := log_le_log (by positivity) (show (edge b N:ℝ)+1 ≤ edge b N*2 by linarith)
    rw [Real.log_mul (by positivity) (by norm_num)] at h'
    rw [Real.log_rpow (by positivity)] at h
    rw [sub_div',div_le_div_iff_of_pos_right (Real.log_pos hn')] <;> try exact (log_pos hn').ne'
    change b*log N/3 ≤ log ((edge b N:ℝ)+1) at h
    linarith
  · filter_upwards [eventually_gt_atTop 1, (edge_top hb).eventually_ge_atTop 1] with N hn he
    have hn' : (1:ℝ) < N := by exact_mod_cast hn
    have he' : (1:ℝ) ≤ edge b N := by exact_mod_cast he
    rw [div_le_iff₀ (Real.log_pos hn')]
    have hv : (edge b N:ℝ) ≤ (N:ℝ)^(b/3) := by
      rw [edge_eq]; exact Nat.floor_le (by positivity)
    exact (log_le_log (by positivity) hv).trans_eq (Real.log_rpow (by positivity) _)

theorem universal {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N => ordinary (edge b N)*log N) atTop
      (𝓝 (exp (-eulerMascheroniConstant)/(b/3))) := by
  refine ((ordinary_limit.comp (edge_top hb)).div (edge_log hb) (by positivity)).congr' ?_
  filter_upwards [(edge_top hb).eventually (eventually_gt_atTop 1)] with N he
  have h := log_pos (by exact_mod_cast he : (1:ℝ) < edge b N)
  change ordinary (edge b N)*log (edge b N) / (log (edge b N) / log N) = _
  rw [div_div_eq_mul_div]
  field_simp

theorem remove_presieve {P T : ℕ} (hp : 0 < P) (ht : P ≤ T) :
    (∏ p : PrimeIndex T P, (1-1/(p.val:ℝ))) * residueDensity P = ordinary T := by
  have eq : (Ioc 0 T).filter Nat.Prime = goodPrimes P T ∪ P.primeFactors := by
    ext p
    simp only [mem_filter,mem_Ioc,goodPrimes,mem_union,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨a,b⟩,pr⟩
      by_cases h : p ∣ P
      · exact Or.inr ⟨pr,h,hp.ne'⟩
      · exact Or.inl ⟨⟨a,b⟩,pr,(pr.coprime_iff_not_dvd.mpr h).symm⟩
    · rintro (⟨h,pr,_⟩|⟨pr,dv,_⟩)
      · exact ⟨h,pr⟩
      · exact ⟨⟨pr.pos,(Nat.le_of_dvd hp dv).trans ht⟩, pr⟩
  have dis : Disjoint (goodPrimes P T) P.primeFactors := by
    refine disjoint_left.mpr fun p h g => ?_
    have pr := (mem_filter.mp h).2
    exact (pr.1.coprime_iff_not_dvd.mp pr.2.symm) (Nat.mem_primeFactors.mp g).2.1
  rw [ordinary,eq,prod_union dis,prod_coe_sort (goodPrimes P T) (fun p : ℕ => 1-1/(p:ℝ))]
  congr 1
  have h := congrArg Rat.cast (α:=ℚ) (β:=ℝ) (Nat.totient_eq_mul_prod_factors P)
  push_cast at h
  simp only [residueDensity,h,one_div]
  field_simp

end
end Erdos287.Scheme13Mertens
