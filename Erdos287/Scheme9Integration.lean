import Erdos287.Scheme2ParityLock
import Erdos287PrimeTheory.ArityEnvelope
import Erdos287PrimeTheory.ProthExtension

/-! Finite consequences of the extended Proth ladder. An independent terminal
pair also excludes small arities when the maximum exceeds the ladder. -/
namespace Erdos287.Scheme9
open Erdos287PrimeTheory Erdos287Certificate Erdos287GapTheory Finset

private theorem obstruction {A : Finset ℕ} (h : IsExceptionalSet A) {q : ℕ}
    (good : Good q) (big : 2283 < q) (small : A.max' h.nonempty < 9*q)
    (lo : A.min' h.nonempty < 2*q) (hi : 2*q ≤ A.max' h.nonempty) : False := by
  have b : BThreshold 8 = 2283 := by decide
  rcases h.gap_le_two (2*q-1) (by omega) (by omega) with hit | hit
  · exact prime_multiple_excluded h (C := 8) good.2 (by decide) (by omega)
      (by omega) _ hit (dvd_refl _)
  · exact prime_multiple_excluded h (C := 8) good.1 (by decide) (by omega)
      (by omega) _ hit ⟨2,by omega⟩

theorem missing_half_window {A : Finset ℕ} (h : IsExceptionalSet A)
    (large : 10000 ≤ A.max' h.nonempty) : ¬Window (A.max' h.nonempty / 2) := by
  intro hw
  obtain ⟨q,hq,lo,hi⟩ := (window_iff _).mp hw
  have first := Scheme2.five_mul_min_le_two_mul_max h (by omega)
  exact obstruction h hq (by omega) (by omega) (by omega) (by omega)

private def terminal : Row := .big 33818187 645 17 5

set_option maxRecDepth 24000 in
private theorem terminal_good : Good terminal.q := terminal.sound (by decide +kernel)

private theorem terminal_bounds :
    987 * 10^199 < terminal.q ∧ terminal.q < 10^202 := by decide +kernel

/-- In addition to the ladder, use 2q−1,2q directly up to M < 5q. -/
theorem max_cutoff {A : Finset ℕ} (h : IsExceptionalSet A)
    (large : 10000 ≤ A.max' h.nonempty) : 493 * 10^200 < A.max' h.nonempty := by
  have ht : 2*10^202+1 < A.max' h.nonempty := by
    by_contra! small
    exact missing_half_window h large (finite_coverage_202 _ (by omega) (by omega))
  by_contra! small
  have first := Scheme2.five_mul_min_le_two_mul_max h (by omega)
  obtain ⟨l,u⟩ := terminal_bounds
  exact obstruction h terminal_good (by omega) (by omega) (by omega) (by omega)

/-- Compare the increasing enumeration with the consecutive harmonic sum. -/
private theorem arity_first {A : Finset ℕ} (h : IsExceptionalSet A) (hk : 2 ≤ A.card) :
    1718 * A.min' h.nonempty ≤ 1000 * A.card + 1718 := by
  let n := A.orderEmbOfFin rfl
  have hn : denominators n = A := A.image_orderEmbOfFin_univ rfl
  have h1 : ∑ i, 1 / (n i : ℚ) = 1 := by
    rw [← sum_denominators_reciprocals_rat n.strictMono, hn]
    simpa only [one_div] using h.sum_inv_eq_one
  let a := n ⟨0,by omega⟩
  have mem : a ∈ A := A.orderEmbOfFin_mem rfl _
  have ha : 1 < a := h.two_le a mem
  have harm := arity_harmonic_bound hk n n.strictMono ha h1
  change Real.exp 1 * ((a:ℝ)-1) ≤ a + (A.card:ℝ)-1 at harm
  have low : (2718:ℝ)/1000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hr : 1718 * (a:ℝ) ≤ 1000 * A.card + 1718 := by
    linarith only [harm,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr ha'.le)]
  have hnat : 1718 * a ≤ 1000 * A.card + 1718 := by exact_mod_cast hr
  exact le_trans (Nat.mul_le_mul_left _ (A.min'_le _ mem)) hnat

theorem extended_cutoffs {A : Finset ℕ} (h : IsExceptionalSet A)
    (ordered : Exceptional A.card (A.max' h.nonempty)) :
    338 * 10^200 < A.card ∧ 493 * 10^200 < A.max' h.nonempty := by
  obtain ⟨hk,hm⟩ := exceptional_arity_cutoffs ordered
  have cut := max_cutoff h (by omega)
  refine ⟨?_,cut⟩
  by_contra! small
  have af := arity_first h (by omega)
  have span : 25 * A.max' h.nonempty < 58 * A.card := by
    have r : 25 * (A.max' h.nonempty : ℝ) < 58 * A.card := by
      linarith only [(exceptional_arity_envelope ordered).2]
    exact_mod_cast r
  obtain ⟨l,u⟩ := terminal_bounds
  exact obstruction h terminal_good (by omega) (by omega) (by omega) (by omega)

/-- A stress test of the two error allowances before the grouped criterion. -/
theorem eleven_margin :
    let u : ℚ := 1/1000000
    let η : ℚ := 3/1000000
    let C : ℚ := 366644/100000
    11*(1+u)/(75000*(1-u)*(1-η)) + (C+u)*(1+u)*(1+η)/((1-u)^2*(1-η)^2)
      < 11/3 - 35/1000000 := by norm_num

end Erdos287.Scheme9
