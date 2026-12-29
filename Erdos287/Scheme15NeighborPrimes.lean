import Erdos287.Scheme15Variance
import Erdos287PrimeTheory.Vendor.RoughNormalization

/-! Test primes between exp((log M)^(3/4)) and M^(1/10).
The reciprocals of primes dividing the slope cost at most one. -/
namespace Erdos287.Scheme15Neighbor
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000

def limit (M : ℝ) : ℝ := exp ((log M)^((3:ℝ)/4))
def ps (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
def band (M : ℝ) := ps (M^((1:ℝ)/10)) \ ps (limit M)

theorem band_large (C : ℝ) :
    ∀ᶠ M : ℝ in atTop, C ≤ freq (band M) ∧ 2*log M ≤ limit M := by
  obtain ⟨B,h⟩ := Mertens.sum_prime_div_eq_log_log
  have tl := Real.tendsto_log_atTop
  have tl2 := tl.comp tl
  have t : Tendsto (fun M : ℝ => (log M)^((3:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp tl
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<3/4)).def
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [tl.eventually_ge_atTop 4, tl2.eventually_ge_atTop
    (4*(C+2*B-log (1/10))),eventually_gt_atTop 1, t.eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop 2,
    tl.eventually little] with M l l2 mp lim mx sm
  change 4*(C+2*B-log (1/10)) ≤ log (log M) at l2
  have lp := Real.log_pos mp
  have a : 2 ≤ limit M := by
    unfold limit; linarith only [lim,add_one_le_exp ((log M)^((3:ℝ)/4))]
  have low := (abs_le.mp (h _ mx)).1
  have high := (abs_le.mp (h _ a)).2
  have le : freq (ps (M^((1:ℝ)/10))) ≤ freq (band M) + freq (ps (limit M)) := by
    rw [freq,band,freq,freq]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ps (M^((1:ℝ)/10)) ⊆ ps (M^((1:ℝ)/10)) \ ps (limit M) ∪ ps (limit M) from
        fun i hi => mem_union.mpr (or_iff_not_imp_right.mpr fun e => mem_sdiff.mpr ⟨hi,e⟩))
      (fun _ _ _ => by positivity)) ?_
    rw [sum_union sdiff_disjoint]
  rw [log_rpow (zero_lt_one.trans mp), log_mul (by norm_num) lp.ne'] at low
  rw [show log (log (limit M)) = ((3:ℝ)/4)*log (log M) by
      rw [limit,log_exp,log_rpow lp]] at high
  constructor
  · unfold freq ps at le
    unfold freq
    linarith only [le,l2,low,high]
  unfold limit
  rw [← log_le_iff_le_exp (by positivity : 0 < 2*log M),log_mul (by norm_num) lp.ne']
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg lp.le ((3:ℝ)/4))] at sm
  linarith only [sm,le_abs_self (log (log M)),lim,log_two_lt_d9]

theorem remove_divisors {d M : ℕ} (dp : 0 < d) (dm : d ≤ M)
    (mx : 1 < (M:ℝ)) (sz : 2*log M ≤ limit M) :
    freq ((band M).filter fun p => p ∣ d) ≤ 1 := by
  let S := (band M).filter fun p => p ∣ d
  have sub : S ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨inb,dv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_sdiff.mp inb).1).2,dv,dp.ne'⟩
  have pos (p) (hp : p ∈ d.primeFactors) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  have sm : (∑ p ∈ S, log p) ≤ log M := by
    refine (sum_le_sum_of_subset_of_nonneg sub
      (fun p hp _ => log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos))).trans ?_
    rw [← Real.log_prod (fun p hp => (pos p hp).ne')]
    apply log_le_log (prod_pos pos)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd dp (Nat.prod_primeFactors_dvd d)).trans dm)
  apply le_of_mul_le_mul_right _ (Real.log_pos mx)
  rw [one_mul, freq, sum_mul]
  refine (sum_le_sum ?_).trans sm
  intro p hp
  have pp := (Nat.mem_primeFactors.mp (sub hp)).1
  have pl : limit M < (p:ℝ) := by
    by_contra! h
    exact (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨pp.pos,Nat.le_floor h⟩,pp⟩)
  have ep : 2 ≤ (p:ℝ) := by exact_mod_cast pp.two_le
  have hp' := pos p (sub hp)
  rw [one_div,inv_mul_le_iff₀ hp']
  have t := log_le_log (by norm_num : (0:ℝ)<2) ep
  nlinarith only [t,log_two_gt_d9,sz,pl,hp']

end
end Erdos287.Scheme15Neighbor

