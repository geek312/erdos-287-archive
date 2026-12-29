import Erdos287.Scheme14DigitExact
import Erdos287.Scheme14ExactCompletion

namespace Erdos287.Scheme14Completion
open Finset Real Scheme14 Scheme14Digit
noncomputable section
set_option maxHeartbeats 1000000

/-- A sufficient condition uniform over the possible loss in the digit stage.
The residue correction determines the target before the sampling rate is chosen. -/
theorem complete_after_digits {M a Y : ℕ} {A₀ P : Finset ℕ}
    {U : ℕ → Finset ℕ} {B : ℕ → ℕ} {c : ℝ}
    (ha : 2 ≤ a) (lo : a ∈ A₀) (hi : M ∈ A₀)
    (span : A₀ ⊆ Icc a M) (gap : ∀ z : ℕ, a ≤ z → z < M → z ∈ A₀ ∨ z+1 ∈ A₀)
    (lists : Lists A₀ M Y (Nat.sqrt M) U) (cover : Coverage Y (Nat.sqrt M) U B)
    (den : (mass A₀).den ∣ Nat.lcmUpto (Nat.sqrt M))
    (pool : ∀ z ∈ P, Safe M A₀ z ∧ z ∣ Nat.lcmUpto Y)
    (small : mass P < 1)
    (large : 4*π ≤ (M:ℝ)^((1:ℝ)/3))
    (cp : 0 < c)
    (sep : ∀ h : ℤ, -(Nat.lcmUpto Y:ℤ) < 2*h → 2*h ≤ Nat.lcmUpto Y →
      (M:ℝ)^((2:ℝ)/3) < |(h:ℝ)| →
      c*(M:ℝ)^((11:ℝ)/60) ≤ ∑ n ∈ P, |(h:ℝ)/n - round ((h:ℝ)/n)|^2)
    (rates : ∀ ξ : ℚ, ξ ≤ mass A₀ - 1 →
      (M:ℚ)*(mass A₀ - 1 - ξ) ≤ 2*((∑ t ∈ Ioc Y (Nat.sqrt M), B t : ℕ):ℚ) →
      0 ≤ ξ ∧ ξ < 1 ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ*(4*π)^3 ≤ 1 ∧
        (ξ:ℝ) = ρ * ∑ n ∈ P, (1:ℝ)/n ∧
        log (Nat.lcmUpto Y) < 8*ρ*(1-ρ)*(c*(M:ℝ)^((11:ℝ)/60))) :
    ∃ A ⊆ A₀, ∃ ex : IsExceptionalSet A, A.min' ex.nonempty = a ∧ A.max' ex.nonempty = M := by
  have mi := (mem_Icc.mp (span hi)).1
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have sz : (P.card:ℝ) ≤ M := by
    have z : P ⊆ range M := fun n hn => mem_range.mpr (pool n hn).1.2.2.2.2.2
    exact Nat.cast_le.mpr ((card_le_card z).trans_eq (card_range _))
  have hl (n : ℕ) (hn : n ∈ P) : (M:ℝ)/2 ≤ n := by
    have t : (M:ℝ) < 2*n := by exact_mod_cast (pool n hn).1.2.2.2.2.1
    linarith
  obtain ⟨A₁,sub,out,_,kept,safe,_,nonneg,cost⟩ :=
    descending_digit_clearing_bounded lists cover den
  obtain ⟨x,y,ρ,hp,hu,rare,mean,tail⟩ :=
    rates (mass A₁-1) (by linarith only [nonneg]) (by
      rwa [show mass A₀ - 1 - (mass A₁ - 1) = mass A₀ - mass A₁ by ring])
  let _ : NeZero (Nat.lcmUpto Y) := ⟨Nat.lcmUpto_ne_zero _⟩
  obtain ⟨_,T,hT,eq⟩ := exact_completion_of_fourier_separation mp large hp hu rare sz hl
    (fun n hn => (pool n hn).2) (by simpa only [mass,one_div] using small)
    x y (excess_grid out) mean cp sep tail
  exact ⟨A₁ \ T,sdiff_subset.trans sub,after_exact_subset ha lo hi span gap sub
    (fun z hz => (safe z hz).2) kept pool hT eq⟩

end
end Erdos287.Scheme14Completion
