import Erdos287PrimeTheory.Scheme17CoprimeBasic

/-! Convolve the coprime Möbius weight with zeta and keep the factor
1/n outside. The quotient is small on primes away from the modulus. -/
namespace Erdos287PrimeTheory.Fusion.CoprimeLocal
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section
set_option maxHeartbeats 1200000

def numerator (t : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime (2*t) then (μ n:ℝ) * n / Nat.totient n else 0,by simp⟩

def kernel (t : ℕ) : ArithmeticFunction ℝ := numerator t * ζ

def divide (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := ⟨fun n => f n/n,by simp⟩

theorem divide_mul (f g : ArithmeticFunction ℝ) :
    divide (f*g) = divide f * divide g := by
  ext n
  change (f*g) n / n = _
  rw [mul_apply,mul_apply,sum_div]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  change f i * g j / n = f i / i * (g j/j)
  rw [div_mul_div_comm,← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hij).1]

theorem coprime_split (X t : ℕ) : coprimeMain X t =
    ∑ d ∈ Icc 1 X, kernel t d / d * muOver (X/d) := by
  have e : divide (numerator t) = divide (kernel t) * divide (μ : ArithmeticFunction ℝ) := by
    rw [← divide_mul,kernel,mul_assoc,coe_zeta_mul_coe_moebius,mul_one]
  have q := sum_mul_Icc (divide (kernel t)) (divide (μ : ArithmeticFunction ℝ)) X
  rw [←e] at q
  refine Eq.trans ?_ (q.trans ?_)
  · rw [coprimeMain,sum_filter]
    apply sum_congr rfl
    intro i hi
    change _ = (if i.Coprime (2*t) then (μ i:ℝ)*i/Nat.totient i else 0)/i
    have ne : (i:ℝ)≠0 := (Nat.cast_pos.mpr (mem_Icc.mp hi).1).ne'
    split
    · field_simp
    · simp
  apply sum_congr rfl
  intro d _
  apply congrArg (fun w => kernel t d / d * w)
  apply sum_congr rfl
  intro j _
  exact congrArg (fun a : ℝ => a/j) (ArithmeticFunction.intCoe_apply (x:=j) (f:=μ))

theorem num_mult (t : ℕ) : (numerator t).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_,?_⟩
  · simp [numerator]
  intro m n _ _ h
  simp only [numerator, coe_mk, Nat.coprime_mul_iff_left, Nat.totient_mul h,
    isMultiplicative_moebius.map_mul_of_coprime h, Nat.cast_mul, Int.cast_mul]
  split_ifs <;> first | ring1 | grind

theorem kernel_mult (t : ℕ) : (kernel t).IsMultiplicative :=
  (num_mult t).mul isMultiplicative_zeta.natCast

private theorem prime_expansion (t p k : ℕ) (hp : p.Prime) :
    kernel t (p^(k+1)) = 1 + numerator t p := by
  rw [kernel,coe_mul_zeta_apply,Nat.divisors_prime_pow hp,sum_map]
  change ∑ i ∈ range (k+1+1), numerator t (p^i) = _
  induction k with
  | zero => simp [sum_range_succ,(num_mult t).map_one]
  | succ k ih =>
    rw [sum_range_succ,ih]
    have h : μ (p^(k+1+1)) = 0 := by
      rw [moebius_apply_prime_pow hp (by omega),if_neg (by omega)]
    simp [numerator,h]

theorem prime_bounds (t p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    |kernel t (p^k)| ≤ 1 ∧ (¬ p ∣ 2*t → |kernel t (p^k)|^2 * p ≤ 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [prime_expansion t p j hp]
  by_cases div : p ∣ 2*t
  · have hn := mt hp.coprime_iff_not_dvd.mp (not_not.mpr div)
    simp [numerator,hn,div]
  have two : p ≠ 2 := by rintro rfl; exact div (dvd_mul_right _ _)
  have lo : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have eq : 1 + numerator t p = -(1/((p:ℝ)-1)) := by
    change 1 + (if p.Coprime (2*t) then (μ p:ℝ)*p/Nat.totient p else 0) = _
    rw [if_pos (hp.coprime_iff_not_dvd.mpr div),Nat.totient_prime hp,
      Nat.cast_sub hp.one_le,Nat.cast_one,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
    have h : 0 < (p:ℝ)-1 := by linarith
    field_simp
    ring
  have h : 0 < (p:ℝ)-1 := by linarith
  rw [eq,abs_neg,abs_of_pos (one_div_pos.mpr h)]
  refine ⟨(div_le_iff₀ h).mpr (by linarith),fun _ => ?_⟩
  rw [div_pow,one_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos h)]
  nlinarith

end
end Erdos287PrimeTheory.Fusion.CoprimeLocal
