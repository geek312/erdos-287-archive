import Erdos287PrimeTheory.DyadicChen
import Erdos287PrimeTheory.QuantitativeDuality
import Mathlib

namespace Erdos287PrimeTheory.Fusion
open Finset ArithmeticFunction Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1300000

open private squareFibre fibre_le square_sum from Erdos287PrimeTheory.DyadicChen

def band (N : ℕ) := (Ioc (N/2) N).filter Nat.Prime

def rough (N m : ℕ) : Prop := ∀ p ∈ m.primeFactorsList, 2*N ≤ p^9

def bad (N : ℕ) := (band N).filter fun q => rough N (companion q) ∧ ¬Squarefree (companion q)

theorem rough_ninth_square_cover {N z : ℕ} (hz : ∀ p : ℕ, 2*N ≤ p^9 → z ≤ p) (zp : 0 < z) :
    (bad N).card ≤ ∑ p ∈ Ico z (2*N+1), 2*N/(p*p) := by
  calc
    _ ≤ ((Ico z (2*N+1)).biUnion (squareFibre N)).card := by
      apply card_le_card
      intro q hq
      obtain ⟨b,r,s⟩ := mem_filter.mp hq
      obtain ⟨hI,hp⟩ := mem_filter.mp b
      have hqN := (mem_Ioc.mp hI).2
      have hq2 := hp.two_le
      have hm : 0 < companion q := by unfold companion; omega
      rw [Nat.squarefree_iff_prime_squarefree] at s
      push Not at s
      obtain ⟨p,pp,hd⟩ := s
      have hd' : p ∣ companion q := (dvd_mul_right p p).trans hd
      have hpz := hz p (r p ((Nat.mem_primeFactorsList_iff_dvd hm.ne' pp).mpr hd'))
      have hpm := Nat.le_of_dvd hm hd'
      refine mem_biUnion.mpr ⟨p, mem_Ico.mpr ⟨hpz,by unfold companion at hpm; omega⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨b, List.all_eq_true.mpr ?_⟩,hd⟩⟩
      intro v hv
      simpa using (r v hv).trans (Nat.pow_le_pow_right
        (Nat.prime_of_mem_primeFactorsList hv).pos (by decide : 9 ≤ 10))
    _ ≤ ∑ p ∈ Ico z (2*N+1), (squareFibre N p).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun p hp => fibre_le N p (zp.trans_le (mem_Ico.mp hp).1)

theorem ninth_square_error (N : ℕ) (hN : 0 < N) :
    ((bad N).card : ℝ) ≤ 2*(2*(N : ℝ))^(8/9 : ℝ) := by
  let X : ℝ := 2*N
  let z := ⌈X^(1/9 : ℝ)⌉₊
  have hx : 0 < X := by dsimp [X]; positivity
  have hr : 0 < X^(1/9 : ℝ) := Real.rpow_pos_of_pos hx _
  have hz : 0 < z := Nat.ceil_pos.mpr hr
  have cutoff (p : ℕ) (h : 2*N ≤ p^9) : z ≤ p := by
    apply Nat.ceil_le.mpr
    have h' : X ≤ (p : ℝ)^9 := by dsimp [X]; exact_mod_cast h
    rw [one_div]
    apply (Real.rpow_inv_le_iff_of_pos hx.le (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) < 9)).mpr
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h'
  have hbound (p : ℕ) : ((2*N/(p*p) : ℕ) : ℝ) ≤ X * (1/(p : ℝ)^2) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have h := Nat.div_mul_le_self (2*N) (p*p)
      have hc : ((2*N/(p*p) : ℕ) : ℝ)*((p : ℝ)*(p : ℝ)) ≤ X := by dsimp [X]; exact_mod_cast h
      rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]; simpa [pow_two] using hc
  have hzb : z ≤ 2*N+1 := by
    apply Nat.le_trans (cutoff (2*N) ?_) (by omega)
    exact Nat.le_self_pow (by norm_num) (2*N)
  have hrz : X^(1/9 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  calc
    ((bad N).card : ℝ) ≤ ∑ p ∈ Finset.Ico z (2*N+1), ((2*N/(p*p) : ℕ) : ℝ) := by
      exact_mod_cast rough_ninth_square_cover cutoff hz
    _ ≤ ∑ p ∈ Finset.Ico z (2*N+1), X*(1/(p : ℝ)^2) :=
      Finset.sum_le_sum fun p _ => hbound p
    _ ≤ X*(2/(z : ℝ)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hx.le
      have h := square_sum hz hzb
      have hv : 0 ≤ (2 : ℝ)/(↑(2*N+1) : ℝ) := by positivity
      linarith
    _ ≤ X*(2/X^(1/9 : ℝ)) := by gcongr
    _ = 2*(2*(N : ℝ))^(8/9 : ℝ) := by
      change X*(2/X^(1/9 : ℝ)) = 2*X^(8/9 : ℝ)
      rw [show (8/9 : ℝ) = 1-1/9 by norm_num, Real.rpow_sub hx, Real.rpow_one]
      ring



end
end Erdos287PrimeTheory.Fusion
