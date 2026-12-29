import Erdos287PrimeTheory.Scheme17EulerLocal

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


variable {d p : ℕ} {s : ℝ} {f : ArithmeticFunction ℝ}

def eulerConstant : ℝ := Real.exp (18 * ∑' n : ℕ, 1/(n:ℝ)^((3:ℝ)/2))

theorem eulerConstant_pos : 0 < eulerConstant := Real.exp_pos _

theorem local_factor (hp : p.Prime) (u : f = modelH d ∨ f = modelK d) (hs : 3/4 ≤ s)
    (n : ℕ) :
    (∑ i ∈ range n, abs_weight f s (p^i)) ≤
      Real.exp (18*(1/(p:ℝ)^((3:ℝ)/2))) * (if p ∣ 2*d then 1+1/(p:ℝ)^s else 1) := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have pos : 0 < (p:ℝ) := zero_lt_one.trans_le a
  let z := ((p:ℝ)^s)⁻¹
  let r := 1/(p:ℝ)^((3:ℝ)/2)
  have zp : 0 ≤ z := by unfold z; positivity
  have rp : 0 ≤ r := by unfold r; positivity
  have b : 6/p*z ≤ 6*r := by
    have t : (p:ℝ)^((3:ℝ)/2) ≤ p*(p:ℝ)^s := by
      refine (rpow_le_rpow_of_exponent_le a (by linarith : (3:ℝ)/2 ≤ 1+s)).trans_eq ?_
      rw [rpow_add pos,rpow_one]
    unfold r z
    rw [show 6/p*((p:ℝ)^s)⁻¹ = 6/(p*(p:ℝ)^s) by ring, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) t
  have c : z^2 ≤ r := by
    unfold z r
    rw [inv_pow,←rpow_mul_natCast pos.le,←one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (rpow_le_rpow_of_exponent_le a (by push_cast;linarith))
  have q := mul_le_mul_of_nonneg_right (euler_first hp u) zp
  have g : 1+18*r ≤ exp (18*r) := by rw [add_comm];exact add_one_le_exp _
  refine (euler_geometric hp u hs n).trans ?_
  change 1+|f p| * z+12*z^2 ≤ exp (18*r) * _
  by_cases h : p ∣ 2*d
  · rw [if_pos h,one_div]
    rw [if_pos h] at q
    exact (show 1+|f p| * z+12*z^2 ≤ (1+18*r)*(1+z) by
      linarith only [q,b,c,mul_nonneg rp zp]).trans
        (mul_le_mul_of_nonneg_right g (by positivity))
  · rw [if_neg h,mul_one]
    rw [if_neg h] at q
    linarith only [q,b,c,g]

theorem euler_bound (dp : 0 < d) (u : f = modelH d ∨ f = modelK d) (hs : 3/4 ≤ s)
    (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, |f n|/(n:ℝ)^s ≤
      eulerConstant * ∏ p ∈ (2*d).primeFactors, (1+1/(p:ℝ)^s) := by
  have mult : f.IsMultiplicative := by
    rcases u with rfl|rfl
    · exact modelH_mult d
    · exact modelK_mult d
  refine (euler_majorant mult s Y).trans ?_
  refine (prod_le_prod (fun p _ => sum_nonneg (fun _ _ => by
      simp only [abs_weight,coe_mk];positivity)) (fun p h =>
      local_factor (Nat.prime_of_mem_primeFactors h) u hs _)).trans ?_
  rw [prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum,←prod_filter]
  apply mul_le_mul _ _ (by positivity) eulerConstant_pos.le
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).sum_le_tsum _
        (fun _ _ => by positivity)) (by norm_num)
  · apply prod_le_prod_of_subset_of_one_le _ (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    intro p hp
    obtain ⟨h,v⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,v,by positivity⟩

end
end Erdos287PrimeTheory.Fusion

