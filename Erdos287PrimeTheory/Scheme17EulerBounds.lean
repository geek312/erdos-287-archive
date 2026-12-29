import Erdos287PrimeTheory.Scheme17EulerProduct

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


private theorem primes_power (s : Finset ℕ) (δ : ℝ) :
    ∏ p ∈ s, (p:ℝ)^δ = ((∏ p ∈ s, p : ℕ):ℝ)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,prod_insert hp,ih,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

private theorem primes_subpower (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0<C ∧ ∀ m : ℕ, 0 < m →
      ∏ p ∈ m.primeFactors, (1+1/(p:ℝ)^((3:ℝ)/4)) ≤ C*(m:ℝ)^δ := by
  obtain ⟨B,u⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2)
  refine ⟨2^B,by positivity,?_⟩
  intro m mp
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (if p<B then (2:ℝ) else 1)*(p:ℝ)^δ := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have p₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      have s : (1:ℝ)+1/(p:ℝ)^((3:ℝ)/4) ≤ 2 := by
        have a := one_le_rpow p₁ (by norm_num : (0:ℝ)≤3/4)
        linarith [one_div_le_one_div_of_le zero_lt_one a]
      split
      · exact s.trans (le_mul_of_one_le_right (by norm_num) (one_le_rpow p₁ hd.le))
      next h => rw [one_mul];exact s.trans (u p (not_lt.mp h))
    _ ≤ _ := by
      rw [prod_mul_distrib,←prod_filter,prod_const,primes_power]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply pow_le_pow_right₀ (by norm_num)
        exact (card_le_card (show m.primeFactors.filter (·<B) ⊆ range B from
          fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)
      · exact Real.rpow_le_rpow (by positivity)
          (Nat.cast_le.mpr (Nat.le_of_dvd mp (Nat.prod_primeFactors_dvd m))) hd.le

theorem model_three_quarters (δ : ℝ) (hd : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ d : ℕ, 1≤d → ∀ Y : ℕ,
      (∑ n ∈ Icc 1 Y, (|modelH d n|+|modelK d n|)/(n:ℝ)^(3/4:ℝ)) ≤ C*(d:ℝ)^δ := by
  obtain ⟨C,cp,u⟩ := primes_subpower δ hd
  have ep := eulerConstant_pos
  refine ⟨2*eulerConstant*C*2^δ,by positivity,?_⟩
  intro d dp Y
  have h := euler_bound (d:=d) (f:=modelH d) dp (Or.inl rfl) (le_refl (3/4)) Y
  have k := euler_bound (d:=d) (f:=modelK d) dp (Or.inr rfl) (le_refl (3/4)) Y
  have q := mul_le_mul_of_nonneg_left (u (2*d) (by omega)) ep.le
  simp only [add_div,sum_add_distrib]
  refine (add_le_add (h.trans q) (k.trans q)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg d)]; ring

theorem parity_logarithmic {d : ℕ} (dp : 1 ≤ d) :
    |parityFactor d| ≤ (1+Real.log d)^6 := by
  have l := log_nonneg (show 1≤(d:ℝ) by exact_mod_cast dp)
  rw [parityFactor]
  split
  · rw [abs_prod]
    calc
      _ ≤ ∏ p ∈ d.primeFactors, (1+1/(p:ℝ))^6 := by
        apply prod_le_prod (fun _ _ => abs_nonneg _)
        intro p hp
        refine (euler_prime_ratio (Nat.prime_of_mem_primeFactors hp)).1.trans ?_
        have a : -2 ≤ 1/(p:ℝ) := by linarith [show 0 ≤ 1/(p:ℝ) by positivity]
        simpa only [Nat.cast_ofNat,mul_one_div] using one_add_mul_le_pow a 6
      _ ≤ _ := by
        rw [prod_pow]
        exact pow_le_pow_left₀ (by positivity) (euler_harmonic dp) _
  · rw [abs_zero];positivity

theorem modelK_harmonic {d : ℕ} (dp : 1 ≤ d) (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, |modelK d n|/(n:ℝ)) ≤ 2*eulerConstant*(1+Real.log d) := by
  have k := euler_bound (d:=d) (f:=modelK d) dp (Or.inr rfl) (by norm_num : (3:ℝ)/4≤1) Y
  simp only [Real.rpow_one] at k
  have u := euler_harmonic (show 0<2*d by omega)
  have l := log_nonneg (show 1≤(d:ℝ) by exact_mod_cast dp)
  have g : 1 + Real.log ((2*d:ℕ):ℝ) ≤ 2*(1+Real.log d) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [log_two_lt_d9]
  exact k.trans ((mul_le_mul_of_nonneg_left (u.trans g) eulerConstant_pos.le).trans_eq (by ring))

theorem model_logarithmic :
    ∃ (C : ℝ) (k : ℕ), 0<C ∧ ∀ d : ℕ, 1≤d → ∀ Y : ℕ,
      |parityFactor d| + (∑ n ∈ Icc 1 Y, |modelK d n|/(n:ℝ)) ≤ C*(1+Real.log d)^k := by
  have ep := eulerConstant_pos
  refine ⟨1+2*eulerConstant,6,by positivity,?_⟩
  intro d dp Y
  have p := log_nonneg (show 1≤(d:ℝ) by exact_mod_cast dp)
  have z := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log d by linarith) (show 1≤6 by decide)
  rw [pow_one] at z
  exact (add_le_add (parity_logarithmic dp) ((modelK_harmonic dp Y).trans
    (mul_le_mul_of_nonneg_left z (by positivity)))).trans_eq (by ring)

end
end Erdos287PrimeTheory.Fusion

