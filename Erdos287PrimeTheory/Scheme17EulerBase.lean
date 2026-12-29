import Erdos287PrimeTheory.Scheme17ModelKernel

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


/-- A finite Euler product, applied below to the divisors of Y!. -/
theorem euler_divisor_sum {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    {m : ℕ} (hm : m ≠ 0) :
    ∑ n ∈ m.divisors, f n =
      ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p+1), f (p^i) := by
  rw [←coe_zeta_mul_apply,(isMultiplicative_zeta.natCast.mul hf).multiplicative_factorization _ hm]
  apply prod_congr m.support_factorization
  intro p h
  dsimp only
  rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors h)]

def abs_weight (f : ArithmeticFunction ℝ) (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |f n|/(n:ℝ)^s,by simp⟩

theorem abs_weight_mult {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (s : ℝ) :
    (abs_weight f s).IsMultiplicative := by
  refine ⟨by simp [abs_weight,hf.1],?_⟩
  intro u v h
  simp only [abs_weight,coe_mk,hf.2 h,abs_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg v),div_mul_div_comm]

theorem euler_majorant {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (s : ℝ) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, |f n|/(n:ℝ)^s ≤
      ∏ p ∈ Y.factorial.primeFactors,
        ∑ i ∈ range (Y.factorial.factorization p+1), abs_weight f s (p^i) := by
  rw [←euler_divisor_sum (abs_weight_mult hf s) (Nat.factorial_ne_zero Y)]
  change ∑ n ∈ Icc 1 Y, abs_weight f s n ≤ _
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨a,b⟩ := mem_Icc.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial a b,Nat.factorial_ne_zero Y⟩
  · intro i _ _
    simp only [abs_weight,coe_mk]
    positivity

theorem euler_harmonic {m : ℕ} (hm : 0 < m) :
    ∏ p ∈ m.primeFactors, (1 + 1/(p:ℝ)) ≤ 1 + Real.log m := by
  let f : ArithmeticFunction ℝ := ⟨fun n => 1/(n:ℝ),by simp⟩
  have hf : f.IsMultiplicative := by
    exact ⟨by simp [f], by intro u v _;simp [f,mul_comm]⟩
  have eq := euler_divisor_sum hf hm.ne'
  calc
    _ ≤ ∑ n ∈ m.divisors, f n := by
      rw [eq]
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have pp : 0 < m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (m.support_factorization.symm ▸ hp))
      have sub : range 2 ⊆ range (m.factorization p+1) := range_mono (by omega)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
        (f:=fun i => f (p^i)) (by intro i _ _;simp only [f,coe_mk];positivity))
      simp [sum_range_succ,f]
    _ ≤ ∑ n ∈ Icc 1 m, 1/(n:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n h
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.divisor_le h⟩
      · intro n _ _
        simp only [f,coe_mk]
        positivity
    _ ≤ _ := by simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log m

end
end Erdos287PrimeTheory.Fusion

