import Erdos287PrimeTheory.SwitchedTransfer
import Erdos287PrimeTheory.Sieve.ChenDivisorLoss

/-! Linear upper sieve on the actual switched affine triprime sequence. -/
open Finset Chen.LinearSieve Erdos287PrimeTheory.RoughSieve
open scoped Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

private theorem triangle_bounds {N : ℕ} {a : Triple} (ha : a ∈ triprimeTriangle N) :
    N ≤ tripleProduct a ∧ tripleProduct a % 4 = 1 := by
  rcases (mem_filter.mp ha).2 with ⟨_,_,_,_,_,_,_,_,hl,_,_,h4⟩
  exact ⟨hl,h4⟩

private theorem ap_eq_divisor_count (N d : ℕ) (hd : 0 < d) :
    switchAP N d = ((triprimeTriangle N).filter (fun a => d ∣ recoveredPrime a)).card := by
  unfold switchAP
  congr 1
  apply filter_congr
  intro a ha
  exact (switch_modulus (triangle_bounds ha).2 hd).symm

/-- The baseline already contains the restriction rst≡1 modulo four. -/
theorem switched_baseline (N : ℕ) : switchAP N 1 = (triprimeTriangle N).card := by
  rw [ap_eq_divisor_count N 1 (by decide)]
  simp

private theorem upper_majorant (z : ℕ) (D : ℝ) (m : ℕ) :
    (if (RoughSieve.primorial z).Coprime m then 1 else 0) ≤
      ∑ d ∈ (RoughSieve.primorial z).divisors, if d ∣ m then upperWeight z D d else 0 := by
  have h0 : RoughSieve.primorial z ≠ 0 := by
    intro h; simpa [h] using odd_primorial z
  have hdiv : (RoughSieve.primorial z).divisors.filter (· ∣ m) =
      (Nat.gcd (RoughSieve.primorial z) m).divisors := by
    ext d
    have hG : Nat.gcd (RoughSieve.primorial z) m ≠ 0 := by simp [h0]
    simp [Nat.mem_divisors,h0,hG,Nat.dvd_gcd_iff]
  rw [← sum_filter,hdiv]
  exact rosserCoefficient_isUpperMoebius (oddPrimes z) (fun _ => primes) (z+1) D _

/-- Only odd squarefree moduli, including 1, can enter the discrepancy sum. -/
theorem switched_modulus_properties {z d : ℕ} (hd : d ∈ (RoughSieve.primorial z).divisors) :
    0 < d ∧ Odd d ∧ Squarefree d := by
  have h := (Nat.mem_divisors.mp hd).1
  refine ⟨Nat.pos_of_mem_divisors hd, Odd.of_dvd_nat (odd_primorial z) h,?_⟩
  apply Squarefree.squarefree_of_dvd h
  unfold RoughSieve.primorial
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
    (fun p hp => (primes hp).squarefree)
  simpa only [← Nat.coprime_iff_isRelPrime] using (Nat.coprime_primes (primes hp) (primes hq)).mpr hne

/-- Signed Rosser majorant, before replacing any progression count by a density. -/
theorem switched_rosser_signed {N z : ℕ} (hz : z ≤ N/2) (D : ℝ) :
    (tripleCount N : ℝ) ≤
      ∑ d ∈ (RoughSieve.primorial z).divisors, upperWeight z D d*(switchAP N d : ℝ) := by
  have hs : switchedSupport N = (triprimeTriangle N).filter (fun a => (recoveredPrime a).Prime) := by
    ext a
    simp only [switchedSupport,triprimeTriangle,mem_filter]
    tauto
  rw [switched_triple_count_eq,hs,natCast_card_filter]
  calc
    _ ≤ ∑ a ∈ triprimeTriangle N, ∑ d ∈ (RoughSieve.primorial z).divisors,
            if d ∣ recoveredPrime a then upperWeight z D d else 0 := by
      apply sum_le_sum
      intro a ha
      refine le_trans ?_ (upper_majorant z D (recoveredPrime a))
      by_cases hp : (recoveredPrime a).Prime
      · have big : z < recoveredPrime a := by
          have h := triangle_bounds ha
          unfold recoveredPrime; omega
        have hcop : (RoughSieve.primorial z).Coprime (recoveredPrime a) := by
          apply Nat.Coprime.symm
          apply hp.coprime_iff_not_dvd.mpr
          intro hd
          obtain ⟨p,hp',hd'⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
          have heq := (Nat.prime_dvd_prime_iff_eq hp (primes hp')).mp hd'
          have hsmall := (sizes hp').2
          omega
        rw [if_pos hp]
        split <;> exact le_rfl
      · rw [if_neg hp]
        split <;> norm_num
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [ap_eq_divisor_count N d (Nat.pos_of_mem_divisors hd),natCast_card_filter,mul_sum]
      simp only [mul_ite,mul_one,mul_zero]

/-- Finite switched upper sieve; the cutoff is strict, including the unit divisor.
The reference mass B can be chosen independently of z and D. -/
theorem switched_rosser_upper {N z : ℕ} {D : ℝ} (hz : z ≤ N/2) (hD : 1 < D) (B : ℝ) :
    (tripleCount N : ℝ) ≤ B*rosserEval (oddPrimes z) primeDensity (z+1) true D +
      ∑ d ∈ (RoughSieve.primorial z).divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(switchAP N d : ℝ) - B/(d.totient : ℝ)| := by
  have main := rosser_main_sum (oddPrimes z) (fun _ => primes) (z+1) true D primeDensity density_mult
  change (∑ d ∈ (RoughSieve.primorial z).divisors, upperWeight z D d*primeDensity d) = _ at main
  refine (switched_rosser_signed hz D).trans ?_
  rw [← main,mul_sum,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases hd : (d : ℝ) < D
  · rw [if_pos hd]
    let E := (switchAP N d : ℝ)-B/d.totient
    have h : upperWeight z D d*E ≤ |E| := calc
      _ ≤ |upperWeight z D d*E| := le_abs_self _
      _ = _ := abs_mul .. 
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg E) (abs_rosserCoefficient_le_one _ _ _ _ _)
    dsimp [E] at h
    rw [primeDensity_apply]
    simp only [div_eq_mul_inv] at h ⊢
    linear_combination h
  · have hzero := rosserCoefficient_eq_zero_of_level (oddPrimes z) (fun _ => primes)
        (z+1) true D hD d (le_of_not_gt hd)
    simp [upperWeight,hzero,hd]

theorem switched_rosser_upper_le {N z : ℕ} {D : ℝ} (hz : z ≤ N/2) (hD : 1 < D) (B : ℝ) :
    (tripleCount N : ℝ) ≤ B*rosserEval (oddPrimes z) primeDensity (z+1) true D +
      ∑ d ∈ (RoughSieve.primorial z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ D),
        |(switchAP N d : ℝ)-B/(d.totient : ℝ)| := by
  refine (switched_rosser_upper hz hD B).trans (add_le_add_right ?_ _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro d hd
  exact mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.le⟩

end
end Erdos287PrimeTheory.Chen
