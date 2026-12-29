import Erdos287PrimeTheory.Scheme17EulerBase

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


variable {d p : ℕ} {s : ℝ} {f : ArithmeticFunction ℝ}

theorem euler_prime_ratio (hp : p.Prime) :
    |(p:ℝ)/(p-2:ℝ)| ≤ 1 + 6/p ∧ |(p:ℝ)/(p-2:ℝ)| ≤ 3 := by
  by_cases two : p = 2
  · norm_num [two]
  have b : 3 ≤ (p:ℝ) := by exact_mod_cast (show 3≤p by have := hp.two_le;omega)
  have a : 0 < (p:ℝ)-2 := by linarith
  rw [abs_of_nonneg (by positivity)]
  constructor
  · rw [div_le_iff₀ a,add_mul,div_mul_eq_mul_div,←sub_le_iff_le_add',
      le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ a];linarith

theorem euler_first (hp : p.Prime) (u : f = modelH d ∨ f = modelK d) :
    |f p| ≤ 6/p + if p ∣ 2*d then 1 else 0 := by
  have eq : |f p| = |modelG d p - 1| := by
    rcases u with rfl|rfl
    · rw [modelH_one d hp]
    · have h := modelK_power d hp (le_refl 1)
      rw [pow_one] at h
      rw [h,abs_sub_comm]
  rw [eq,modelG_prime d hp]
  split
  next => rw [zero_sub,abs_neg,abs_one];simp; positivity
  next n =>
    have ne : p ≠ 2 := by intro e;subst p; exact n (dvd_mul_right 2 d)
    have b : 3 ≤ (p:ℝ) := by exact_mod_cast (show 3≤p by have := hp.two_le;omega)
    have a : 0 < (p:ℝ)-2 := by linarith
    have l : 1 ≤ (p:ℝ)/(p-2:ℝ) := (one_le_div a).mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith [(euler_prime_ratio hp).1,le_abs_self ((p:ℝ)/(p-2:ℝ))]

theorem euler_tail (hp : p.Prime) (u : f = modelH d ∨ f = modelK d)
    {j : ℕ} (l : 2 ≤ j) : |f (p^j)| ≤ 3 := by
  have z : |modelG d p| ≤ 3 := by
    rw [modelG_prime d hp]
    split
    · norm_num
    · exact (euler_prime_ratio hp).2
  rcases u with rfl|rfl
  · by_cases t : j = 2
    · rw [t,modelH_two d hp,abs_neg];exact z
    rw [modelH_big d hp (by omega : 3≤j)];norm_num
  rw [modelK_power d hp (by omega : 1≤j)]
  have g : 0 ≤ modelG d p := by
    rw [modelG_prime d hp]
    have pos : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    split
    · exact le_rfl
    exact div_nonneg (by positivity) (sub_nonneg.mpr pos)
  rw [abs_of_nonneg g] at z
  exact abs_le.mpr (by constructor <;>linarith)

theorem euler_ratio_small (hp : p.Prime) (hs : 3/4 ≤ s) :
    ((p:ℝ)^s)⁻¹ ≤ 3/4 := by
  have pp : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have q : (4:ℝ)/3 ≤ 2^((3:ℝ)/4) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4≠0 by decide)).mp
    rw [←rpow_mul_natCast (by norm_num),show (3:ℝ)/4*↑(4:ℕ)=↑(3:ℕ) by norm_num,rpow_natCast]
    norm_num
  have r := q.trans ((rpow_le_rpow (by norm_num) pp (by norm_num : (0:ℝ)≤3/4)).trans
    (rpow_le_rpow_of_exponent_le (by linarith) hs))
  rw [←one_div,div_le_iff₀ (by positivity)]
  linarith

theorem euler_geometric (hp : p.Prime) (u : f = modelH d ∨ f = modelK d) (hs : 3/4 ≤ s)
    (n : ℕ) :
    (∑ i ∈ range n, abs_weight f s (p^i)) ≤
      1 + |f p| *((p:ℝ)^s)⁻¹ + 12*(((p:ℝ)^s)⁻¹)^2 := by
  let z := ((p:ℝ)^s)⁻¹
  have lb : 0 ≤ z := by unfold z;positivity
  have ub : z ≤ 3/4 := euler_ratio_small hp hs
  have v := hasSum_geometric_of_lt_one lb (show z<1 by linarith)
  have geo : ∑ i ∈ range n, z^i ≤ 4 := by
    refine ((v.summable.sum_le_tsum (range n) (fun _ _ => by positivity)).trans v.tsum_eq.le).trans ?_
    rw [←one_div,div_le_iff₀ (by linarith : 0<1-z)];linarith
  have fp : f 1=1 := by
    rcases u with rfl|rfl
    · exact (modelH_mult d).1
    · exact (modelK_mult d).1
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ 2+n by omega))
    (fun _ _ _ => by simp only [abs_weight,coe_mk];positivity)).trans ?_
  rw [sum_range_add]
  have head : ∑ i ∈ range 2, abs_weight f s (p^i) = 1+|f p| *z := by
    simp [sum_range_succ,abs_weight,fp,z,div_eq_mul_inv]
  rw [head]
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ range n, 3 * (z^2*z^i) := by
      apply sum_le_sum
      intro i _
      have t : abs_weight f s (p^(2+i)) = |f (p^(2+i))| * z^(2+i) := by
        rw [abs_weight,coe_mk,Nat.cast_pow,div_eq_mul_inv,
          ←rpow_natCast_mul (by positivity),mul_comm (↑(2+i:ℕ):ℝ),rpow_mul_natCast (by positivity),
          ←inv_pow]
      rw [t,pow_add z]
      exact mul_le_mul_of_nonneg_right (euler_tail hp u (j:=2+i) (by omega)) (by positivity)
    _ ≤ 12*z^2 := by rw [←mul_sum,←mul_sum];linarith [mul_le_mul_of_nonneg_left geo (sq_nonneg z)]

end
end Erdos287PrimeTheory.Fusion

