import Mathlib

/-! Möbius splitting and the prime diagonal from the open-math-agents reduction R1.H2.R1 by @Alewawa. -/
open scoped BigOperators Classical
namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1

lemma divisor_split (n : ℕ) (z : ℝ) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) +
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) > z),
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) =
    ArithmeticFunction.vonMangoldt n := by
  have hs := Finset.sum_filter_add_sum_filter_not n.divisors
    (fun d : ℕ => (d : ℝ) ≤ z) (fun d => (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d)
  simp only [not_le] at hs
  rw [hs]
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
    -ArithmeticFunction.vonMangoldt n at h
  rw [h, neg_neg]

lemma diagonal (N : ℕ) :
    (∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0) =
    ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ArithmeticFunction.vonMangoldt (2 * q - 1) := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  have hqN := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  let n := 2 * q - 1
  have he (p : ℕ) : (p + 1 = 2 * q) ↔ p = n := by dsimp [n]; omega
  simp_rw [he, Finset.sum_ite_eq']
  by_cases hp : n.Prime
  · have hs := hp.squarefree
    have hle : n ≤ 2 * N := by dsimp [n]; omega
    change (if n ∈ _ then Real.log n * Real.log q else 0) =
      (if N ≤ n ∧ Squarefree n then Real.log q * ArithmeticFunction.vonMangoldt n else 0)
    simp only [Finset.mem_filter, Finset.mem_Icc, hle, hp, hs, and_true,
      ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm (Real.log n)]
  · have hz (hs : Squarefree n) : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun h =>
        hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, h⟩)
    change (if n ∈ _ then _ else _) = (if N ≤ n ∧ Squarefree n then _ else _)
    rw [if_neg (fun h => hp (Finset.mem_filter.mp h).2)]
    split_ifs with h
    · rw [hz h.2, mul_zero]
    · rfl


end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1
