import Erdos287PrimeTheory.DyadicChen
import Erdos287PrimeTheory.QuantitativeDuality
import Mathlib

namespace Erdos287PrimeTheory.Fusion
open Finset ArithmeticFunction Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem minus_eval {f g : ArithmeticFunction ℤ} {x : ℕ} : (f-g) x = f x - g x := rfl

def smallMu (U : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ U then μ n else 0, by simp⟩

def beta (U : ℕ) : ArithmeticFunction ℤ := 1 - smallMu U * ζ

theorem beta_formula (U s : ℕ) :
    beta U s = (if s = 1 then 1 else 0) - ∑ m ∈ s.divisors with m ≤ U, μ m := by
  rw [beta, minus_eval, one_apply, coe_mul_zeta_apply, sum_filter]
  rfl

theorem beta_zero {U s : ℕ} (hs : s ≤ U) : beta U s = 0 := by
  have e : (smallMu U * ζ) s = (μ * ζ) s := by
    rw [coe_mul_zeta_apply, coe_mul_zeta_apply]
    exact sum_congr rfl fun i hi =>
      if_pos ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
        (Nat.mem_divisors.mp hi).1).trans hs)
  rw [beta, minus_eval, e, moebius_mul_coe_zeta, sub_self]

theorem truncated_support {U a : ℕ} (ha : U^2 < a) :
    (smallMu U * smallMu U) a = 0 := by
  rw [mul_apply]
  apply sum_eq_zero
  intro x hx
  have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases l : x.1 ≤ U
  · have r : ¬ x.2 ≤ U := fun r => ha.not_ge (by rw [← h,pow_two]; exact Nat.mul_le_mul l r)
    exact mul_eq_zero_of_right _ (if_neg r)
  · exact mul_eq_zero_of_left (if_neg l) _

theorem vaughan_mu_exact (U k : ℕ) :
    μ k = 2*smallMu U k -
      (∑ a ∈ k.divisors with a ≤ U^2, (smallMu U * smallMu U) a) +
      ∑ x ∈ k.divisorsAntidiagonal with U < x.1 ∧ U < x.2, μ x.1 * beta U x.2 := by
  have alg : μ = smallMu U + smallMu U - (smallMu U * smallMu U)*ζ +
      (μ-smallMu U)*beta U := by
    rw [beta]
    linear_combination smallMu U * (moebius_mul_coe_zeta)
  have mid : ((smallMu U * smallMu U)*ζ) k =
      ∑ a ∈ k.divisors with a ≤ U^2, (smallMu U * smallMu U) a := by
    rw [coe_mul_zeta_apply, sum_filter]
    apply sum_congr rfl
    intro a _
    split
    · rfl
    · exact truncated_support (by omega)
  have tail : ((μ-smallMu U)*beta U) k =
      ∑ x ∈ k.divisorsAntidiagonal with U < x.1 ∧ U < x.2, μ x.1 * beta U x.2 := by
    rw [mul_apply, sum_filter]
    apply sum_congr rfl
    intro x _
    rw [minus_eval]
    by_cases r : U < x.2
    · by_cases l : U < x.1
      · simp [smallMu, l, r, not_le_of_gt l]
      · simp [smallMu, l, not_lt.mp l]
    · simp [r,beta_zero (not_lt.mp r)]
  have v := congrArg (fun f : ArithmeticFunction ℤ => f k) alg
  simp only [ArithmeticFunction.add_apply, minus_eval, mid, tail] at v
  rwa [two_mul]

end
end Erdos287PrimeTheory.Fusion
