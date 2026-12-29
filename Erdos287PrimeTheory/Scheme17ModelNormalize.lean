import Erdos287PrimeTheory.Scheme17ModelKernel
import Erdos287PrimeTheory.EbadiLocalSupply

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000

open ErdosSeriesLimit

def modelEuler (d n : ℕ) : ℝ := modelH d n / n

theorem modelEuler_local (d : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, modelEuler d (p^j)) =
      1 + (modelG d p - 1)/p - modelG d p/(p:ℝ)^2 := by
  rw [tsum_eq_sum (s:=range 3)]
  · simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,modelEuler,
      (modelH_mult d).1,modelH_one d hp,modelH_two d hp,Nat.cast_pow,
      div_one]
    ring
  intro j hj
  rw [mem_range] at hj
  simp [modelEuler,modelH_big d hp (by omega : 3 ≤ j)]

def adjust (d p : ℕ) : ℝ :=
  if p ∣ d then (p:ℝ)/(p-2) * (1-(p:ℝ)⁻¹) else 1

theorem modelEuler_cancel {d : ℕ} (odd : Odd d) (p : Nat.Primes) :
    localFactor p * (∑' j : ℕ, modelEuler d ((p:ℕ)^j)) * adjust d p = 1 := by
  obtain ⟨p,hp⟩ := p
  change localFactor p * (∑' j : ℕ, modelEuler d (p^j)) * adjust d p = 1
  rw [modelEuler_local d hp,modelG_prime d hp]
  by_cases eq : p = 2
  · subst p
    have nd := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr odd)
    norm_num [localFactor,adjust,nd]
  have n : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  have h₃ : (p:ℝ) ≠ 0 := by linarith
  simp only [localFactor,adjust,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    eq,false_or]
  by_cases dvd : p ∣ d <;> simp only [dvd,if_true,if_false] <;>
    field_simp <;> ring

theorem modelEuler_normalization {d : ℕ} (odd : Odd d) (sf : Squarefree d)
    (hs : Summable (fun n => ‖modelEuler d n‖)) :
    2*twinPrimeConstant * parityFactor d * (∑' n, modelEuler d n) * d.totient = d := by
  have a := EulerProduct.eulerProduct_hasProd (f:=modelEuler d)
    (by simp [modelEuler,(modelH_mult d).1])
    (fun {m n} h => by rw [modelEuler,(modelH_mult d).2 h,modelEuler,modelEuler,
       Nat.cast_mul,mul_div_mul_comm]) hs (by simp [modelEuler])
  let S := d.primeFactors.subtype Nat.Prime
  have dp : d ≠ 0 := by rintro rfl;norm_num at odd
  have b : HasProd (fun p : Nat.Primes => adjust d p)
      (∏ p ∈ S, adjust d p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have nd : ¬(p:ℕ) ∣ d := by
      intro z
      exact hp (mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2,z,dp⟩))
    exact if_neg nd
  have id := ((local_product.mul a).mul b).congr_fun (modelEuler_cancel odd · |>.symm)
  have u := id.unique hasProd_one
  rw [signed_sum_eq] at u
  have adj : (∏ p ∈ S, adjust d p) =
      parityFactor d * ∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹) := by
    unfold S
    rw [prod_subtype_of_mem (adjust d) (fun _ i => Nat.prime_of_mem_primeFactors i),
      parityFactor,if_pos ⟨odd,sf⟩,←prod_mul_distrib]
    exact prod_congr rfl fun p hp => if_pos (Nat.dvd_of_mem_primeFactors hp)
  have phi : (d.totient:ℝ) = (d:ℝ)*∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹) := by
    have v := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors d)
    push_cast at v;exact v
  rw [adj] at u
  rw [phi]
  linear_combination (d:ℝ)*u

end
end Erdos287PrimeTheory.Fusion

