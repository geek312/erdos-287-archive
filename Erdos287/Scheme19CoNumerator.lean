import Erdos287.Scheme18MassCapacityDuality
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


open private lcmUpTo_eq from Erdos287.SharedBasic

open Scheme9Paths
open private no_prime_lcm from Erdos287.Scheme9PropagationPaths

variable {M b q : ℕ} {S : Finset ℕ}

theorem row_numerator_height (sub : S ⊆ Icc 1 b) :
    cofactorNumerator b S ≤ b*4^b := by
  have h : S.card ≤ b := by simpa [Nat.card_Icc] using card_le_card sub
  calc
    _ ≤ ∑ _j ∈ S, lcmUpTo b := sum_le_sum fun _ _ => Nat.div_le_self _ _
    _ = S.card * b.lcmUpto := by rw [sum_const,smul_eq_mul,lcmUpTo_eq]
    _ ≤ _ := Nat.mul_le_mul h (Erdos287GapTheory.lcmUpto_le_four_pow b)

/-- Only primes strictly above the square root are charged. -/
def highDivisors (M n : ℕ) := n.primeFactors.filter (M.sqrt < ·)

theorem row_prime_log_bound (m : 0 < M) {n : ℕ} (pos : 0 < n) :
    ((highDivisors M n).card:ℝ)*log M ≤ 2*log n := by
  let H := highDivisors M n
  have d : (∏ p ∈ H, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have s : (∑ p ∈ H, log (p:ℝ)) ≤ log n := by
    have pp : 0 < ∏ p ∈ H, p := Nat.pos_of_dvd_of_pos d pos
    have l := log_le_log (Nat.cast_pos.mpr pp)
      (Nat.cast_le.mpr (Nat.le_of_dvd pos d) : (↑(∏ p ∈ H,p):ℝ) ≤ n)
    rw [Nat.cast_prod,log_prod (fun p (h : p ∈ H) => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).ne_zero)] at l
    exact l
  apply le_trans _ (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2))
  change (H.card:ℝ)*log M ≤ _
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have l : M < p^2 := by rw [sq];exact Nat.sqrt_lt.mp (mem_filter.mp hp).2
  simpa [Real.log_pow] using log_le_log (Nat.cast_pos.mpr m)
    (show (M:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast l.le)

theorem row_prime_count (m : 0 < M) (sub : S ⊆ Icc 1 b) :
    ((highDivisors M (cofactorNumerator b S)).card:ℝ)*log M ≤ 6*b := by
  by_cases ne : S.Nonempty
  · have p := (cofactorNumerator_bounds ne sub).1
    have h : cofactorNumerator b S ≤ 2^(3*b) := calc
      _ ≤ b*4^b := row_numerator_height sub
      _ ≤ 2^b * 4^b := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
      _ = 2^(3*b) := by rw [← mul_pow,pow_mul]; rfl
    have u := log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h)
    rw [Nat.cast_pow, Nat.cast_ofNat,log_pow] at u
    push_cast at u
    have w := row_prime_log_bound m p
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) b)]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [cofactorNumerator,highDivisors]

theorem row_numerator_zero_iff (hp : q.Prime) (bq : b < q) (sub : S ⊆ Icc 1 b) :
    (∑ j ∈ S, (j:ZMod q)⁻¹) = 0 ↔ q ∣ cofactorNumerator b S := by
  have : Fact q.Prime := ⟨hp⟩
  have d : (lcmUpTo b : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (no_prime_lcm hp bq)
  have t : (lcmUpTo b : ZMod q)*(∑ j ∈ S, (j:ZMod q)⁻¹) = (cofactorNumerator b S : ZMod q) := by
    rw [cofactorNumerator,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
    have nz : (j:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt lo (hi.trans_lt bq))
    rw [←div_eq_mul_inv,div_eq_iff nz,←Nat.cast_mul,Nat.div_mul_cancel (dvd_lcmUpTo lo hi).1]
  rw [←ZMod.natCast_eq_zero_iff,←t,mul_eq_zero,or_iff_right d]

end
end Erdos287.Scheme19Row
