import Erdos287.Scheme16DivGcd
import Erdos287.Scheme16DivCount
import Erdos287.Scheme16DivReduction

/-! Arithmetic progression divisor moments, with signed terms and an explicit loss. -/
namespace Erdos287.Scheme16Div
open Finset

theorem restricted (k J : ℕ) (a d : ℤ) (hd : d ≠ 0) (hJ : 0 < J)
    (A : Finset ℕ) (hA : A ⊆ range J) :
    ∑ i ∈ A, ∑ l ∈ (Icc 1 J).filter (· ∣ (a+d*i).natAbs), (l.divisors.card : ℝ)^k ≤
      2 * J * ((d.natAbs.divisors.card:ℝ)^(k+1) * (1+Real.log J)^(2^k : ℕ)) := by
  simp only [sum_filter]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (gcd_moment k hJ (Int.natAbs_pos.mpr hd)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (count hl a d hA) (by positivity))
  exact le_of_eq (by ring)

/-- The positions may be restricted arbitrarily. Indices giving a zero term
can simply be omitted, and the initial term and step may have either sign. -/
theorem progression (k B J : ℕ) (a d : ℤ) (hd : d ≠ 0) (hJ : 0 < J)
    (A : Finset ℕ) (hA : A ⊆ range J)
    (hs : ∀ i ∈ A, (a+d*i).natAbs ≠ 0 ∧ (a+d*i).natAbs ≤ J^B) :
    ∑ i ∈ A, ((a+d*(i:ℕ)).natAbs.divisors.card:ℝ)^k ≤
      (2:ℝ)^(2*B*k+1) * J * (d.natAbs.divisors.card : ℝ)^(2*B*k+1) *
        (1+Real.log J)^(2^(2*B*k) : ℕ) := by
  apply le_trans (sum_le_sum (fun i hi =>
    weight k B hJ (Nat.pos_of_ne_zero (hs i hi).1) (hs i hi).2))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (restricted (2*B*k) J a d hd hJ A hA) (by positivity))
  rw [pow_succ (2:ℝ)]
  exact le_of_eq (by ring)

end Erdos287.Scheme16Div

