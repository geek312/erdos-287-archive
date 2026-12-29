import Erdos287PrimeTheory.Scheme17Summatory

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000

def modelG (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime d then parityFactor n else 0,by simp [parityFactor]⟩

def twistedG (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n:ℝ) * modelG d n,by simp⟩

def modelH (d : ℕ) : ArithmeticFunction ℝ := μ * modelG d
def modelK (d : ℕ) : ArithmeticFunction ℝ := ζ * twistedG d

theorem modelG_mult (d : ℕ) : (modelG d).IsMultiplicative := by
  constructor
  · simp [modelG,parityFactor]
  intro a b co
  simp only [modelG,coe_mk,Nat.coprime_mul_iff_left,parityFactor_mul co]
  split_ifs <;> simp_all

theorem twistedG_mult (d : ℕ) : (twistedG d).IsMultiplicative := by
  constructor
  · simp [twistedG,(modelG_mult d).1]
  intro a b co
  simp only [twistedG,coe_mk,isMultiplicative_moebius.2 co,
    (modelG_mult d).2 co, Int.cast_mul];ring

theorem modelH_mult (d : ℕ) : (modelH d).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (modelG_mult d)

theorem modelK_mult (d : ℕ) : (modelK d).IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul (twistedG_mult d)

theorem modelG_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    modelG d p = if p ∣ 2*d then 0 else (p:ℝ)/(p-2:ℝ) := by
  by_cases h : p = 2
  · subst p;norm_num [modelG,parityFactor]
  simp [modelG,parityFactor,hp.odd_of_ne_two h,hp.squarefree,hp.primeFactors,
    hp.coprime_iff_not_dvd,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,h,ite_not]

theorem modelG_big (d : ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 2 ≤ j) :
    modelG d (p^j) = 0 := by
  have no : ¬Squarefree (p^j) := by
    rw [← moebius_ne_zero_iff_squarefree,moebius_apply_prime_pow hp (by omega : j ≠ 0)]
    simp [show j ≠ 1 by omega]
  simp [modelG,parityFactor,no]

theorem modelH_zeta (d : ℕ) : ζ * modelH d = modelG d := by
  rw [modelH,← mul_assoc,coe_zeta_mul_coe_moebius,one_mul]

theorem modelK_mu (d : ℕ) : μ * modelK d = twistedG d := by
  rw [modelK,←mul_assoc,coe_moebius_mul_coe_zeta,one_mul]

theorem modelH_diff (d : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    modelH d (p^(j+1)) = modelG d (p^(j+1)) - modelG d (p^j) := by
  rw [←modelH_zeta,coe_zeta_mul_apply,coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp,sum_range_succ]
  ring

theorem modelH_one (d : ℕ) {p : ℕ} (hp : p.Prime) :
    modelH d p = modelG d p - 1 := by
  simpa [(modelG_mult d).1] using modelH_diff d hp 0

theorem modelH_two (d : ℕ) {p : ℕ} (hp : p.Prime) :
    modelH d (p^2) = -modelG d p := by
  rw [modelH_diff d hp 1,modelG_big d hp (by decide : 2 ≤ 2),pow_one,zero_sub]

theorem modelH_big (d : ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 3 ≤ j) :
    modelH d (p^j) = 0 := by
  obtain _|j := j
  · omega
  rw [modelH_diff d hp j,modelG_big d hp (by omega : 2 ≤ j+1),
      modelG_big d hp (by omega : 2 ≤ j),sub_zero]

theorem modelK_power (d : ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    modelK d (p^j) = 1 - modelG d p := by
  rw [modelK,coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
  have sub : range 2 ⊆ range (j+1) := range_mono (by omega)
  rw [←sum_subset sub (by
    intro i hi h
    rw [mem_range] at h
    simp [twistedG,modelG_big d hp (by omega : 2 ≤ i)])]
  simp [sum_range_succ,twistedG,(modelG_mult d).1,moebius_apply_prime hp]
  ring

end
end Erdos287PrimeTheory.Fusion

