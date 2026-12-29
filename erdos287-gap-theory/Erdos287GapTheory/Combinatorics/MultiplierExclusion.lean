import Erdos287GapTheory.Combinatorics.Arithmetic
import Erdos287GapTheory.Combinatorics.Intervals

namespace Erdos287GapTheory
open Finset Real

/-- Summing log increments gives the endpoint bound without an additive loss. -/
theorem endpoint_ratio {r : ℕ} (s : Fin (r+1) → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s 0) (htotal : ∑ i, 1 / (s i : ℚ) = 1)
    (hg : ∀ i : Fin r, s i.succ - s i.castSucc ≤ 2) :
    (s (Fin.last r) : ℝ) ≤ Real.exp 2 * s 0 := by
  have hp (i : Fin (r+1)) : (0 : ℝ) < s i := by
    exact_mod_cast (show 0 < s i from (by omega : 0 < s 0).trans_le
      (hs.monotone (Fin.zero_le i)))
  let f := fun i : Fin (r+1) => Real.log (s i : ℝ)
  have step (i : Fin r) : f i.succ - f i.castSucc ≤ 2 * (1 / (s i.castSucc : ℝ)) := by
    have hh : (s i.succ : ℝ) ≤ s i.castSucc + 2 := by
      exact_mod_cast (show s i.succ ≤ s i.castSucc + 2 by have := hg i; omega)
    have h := Real.log_le_sub_one_of_pos (div_pos (hp i.succ) (hp i.castSucc))
    rw [Real.log_div (hp _).ne' (hp _).ne'] at h
    refine h.trans ?_
    calc
      _ = ((s i.succ : ℝ) - s i.castSucc) / s i.castSucc := by
        rw [sub_div, div_self (hp _).ne']
      _ ≤ 2 / (s i.castSucc : ℝ) := div_le_div_of_nonneg_right (by linarith) (hp _).le
      _ = _ := by ring
  have htel : (∑ i : Fin r, (f i.succ - f i.castSucc)) = f (Fin.last r) - f 0 := by
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    rw [sum_sub_distrib]
    linarith
  have hsum := (sum_reciprocals_rat_iff_real s).mp htotal
  rw [Fin.sum_univ_castSucc] at hsum
  have hpart : (∑ i : Fin r, 1 / (s i.castSucc : ℝ)) ≤ 1 := by
    have := (one_div_pos.mpr (hp (Fin.last r))).le
    linarith
  have H := Finset.sum_le_sum (s := univ) (fun i _ => step i)
  rw [htel, ← Finset.mul_sum] at H
  have hlog : Real.log ((s (Fin.last r) : ℝ) / s 0) ≤ 2 := by
    rw [Real.log_div (hp _).ne' (hp _).ne']
    change f (Fin.last r) - f 0 ≤ 2
    linarith
  exact (div_le_iff₀ (hp 0)).mp ((Real.log_le_iff_le_exp (div_pos (hp _) (hp _))).mp hlog)

theorem lower_endpoint_lock {r : ℕ} (s : Fin (r+1) → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s 0) (htotal : ∑ i, 1 / (s i : ℚ) = 1)
    (hg : ∀ i : Fin r, s i.succ - s i.castSucc ≤ 2) :
    Real.exp (-2) * s (Fin.last r) ≤ s 0 ∧ (s (Fin.last r) : ℝ) / 8 < s 0 := by
  have h := endpoint_ratio s hs hfirst htotal hg
  have hp : 0 < (s 0 : ℝ) := by exact_mod_cast (by omega : 0 < s 0)
  have he : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  constructor
  · rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  · linarith [mul_lt_mul_of_pos_right he hp]

/-- All multiples of an eligible prime are absent, for every multiplier. -/
theorem multiplier_exclusion {S : Finset ℕ} {M C p : ℕ} (hp : p.Prime)
    (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (hlarge : max (M/(C+1)) (B C) < p) (a : ℕ) : a*p ∉ S := by
  have h := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hm := (Nat.div_lt_iff_lt_mul (Nat.succ_pos C)).mp h
  have hq : M / p < C+1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [Nat.mul_comm] using hm)
  exact fun ha => forbiddenPrime_of_quotient_le hp bounds hsum (by omega : M / p ≤ C)
    (lt_of_le_of_lt (le_max_right _ _) hlarge) _ ha (dvd_mul_left _ _)

/-- A pair inside the denominator span forces a gap. The harmonic bound
supplies the left endpoint independently of the particular representation. -/
theorem adjacent_excluded_multiples {r C m p q a b : ℕ} (hr : 2 ≤ r)
    (s : Fin r → ℕ) (hs : StrictMono s) (hf : 1 < s ⟨0, by omega⟩)
    (h1 : ∑ i, 1 / (s i : ℚ) = 1) (hp : p.Prime) (hq : q.Prime)
    (hpq : max (s ⟨r-1, by omega⟩/(C+1)) (B C) < min p q)
    (hm : (s ⟨r-1, by omega⟩ : ℝ) / Real.exp 1 + 1 ≤ m)
    (hM : m+1 ≤ s ⟨r-1, by omega⟩) (ha : m = a*p) (hb : m+1 = b*q) :
    3 ≤ max_gap r s := by
  have hfirst := first_denominator_le_div_exp_add_one hr hs hf ((sum_reciprocals_rat_iff_real s).mp h1)
  have bounds (n : ℕ) (hn : n ∈ denominators s) : 0 < n ∧ n ≤ s ⟨r-1, by omega⟩ := by
    have hh := denominators_bounds (by omega) hs hn
    exact ⟨by omega, hh.2⟩
  have total := (sum_denominators_reciprocals_rat hs).trans h1
  apply three_le_max_gap_of_consecutive_omissions hr s (by exact_mod_cast hfirst.trans hm) hM
  · rw [ha]
    exact multiplier_exclusion hp bounds total (hpq.trans_le (min_le_left _ _)) a
  · rw [hb]
    exact multiplier_exclusion hq bounds total (hpq.trans_le (min_le_right _ _)) b
end Erdos287GapTheory
