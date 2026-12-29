import Mathlib

namespace Erdos287GapTheory.Maynard
open Complex

theorem beta_slice (a b : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in 0..u, (x : ℂ)^a * ((u : ℂ)-x)^b) =
    (u : ℂ)^(a+b+1) * (a.factorial * b.factorial / ((a+b+1).factorial : ℂ)) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simp
  have ha : 0 < ((a : ℂ)+1).re := by simp; positivity
  have hb : 0 < ((b : ℂ)+1).re := by simp; positivity
  have H := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  have hs : (a : ℂ)+1+((b : ℂ)+1) = ((a+b+1 : ℕ) : ℂ)+1 := by push_cast; ring
  rw [hs, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at H
  have nz : (((a+b+1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have beta : Complex.betaIntegral (a+1) (b+1) =
      (a.factorial * b.factorial / ((a+b+1).factorial : ℂ)) := by
    apply (eq_div_iff nz).mpr
    simpa only [mul_comm] using H.symm
  have hs' : (a : ℂ)+1+((b : ℂ)+1)-1 = ((a+b+1 : ℕ) : ℂ) := by push_cast; ring
  simpa only [add_sub_cancel_right, Complex.cpow_natCast, hs', beta] using
    Complex.betaIntegral_scaled ((a : ℂ)+1) ((b : ℂ)+1) h

noncomputable def simplexMonomial (b : ℕ) : List ℕ → ℝ → ℂ
  | [], u => (u : ℂ)^b
  | a :: rest, u => ∫ x in 0..u, (x : ℂ)^a * simplexMonomial b rest (u-x)

/-- The Dirichlet moment on a simplex of any finite dimension, with slack
raised to b. The simplex is expressed as successive one-dimensional integrals. -/
theorem simplex_monomial (b : ℕ) (exps : List ℕ) {u : ℝ} (hu : 0 ≤ u) :
    simplexMonomial b exps u =
      (u : ℂ)^(exps.length+exps.sum+b) *
      (((exps.map Nat.factorial).prod * b.factorial : ℕ) : ℂ) /
      ((exps.length+exps.sum+b).factorial : ℂ) := by
  induction exps generalizing u with
  | nil =>
    simp [simplexMonomial, Nat.factorial_ne_zero]
  | cons a rest ih =>
    let n := rest.length + rest.sum + b
    let c : ℂ := (((rest.map Nat.factorial).prod * b.factorial : ℕ) : ℂ) / n.factorial
    have eq : simplexMonomial b (a::rest) u =
        ∫ x in 0..u, ((x : ℂ)^a * ((u : ℂ)-x)^n) * c := by
      unfold simplexMonomial
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hu] at hx
      change (x : ℂ)^a * simplexMonomial b rest (u-x) = _
      rw [ih (sub_nonneg.mpr hx.2), Complex.ofReal_sub]
      dsimp [c,n]
      ring
    rw [eq, intervalIntegral.integral_mul_const, beta_slice a n hu]
    have he : (a::rest).length + (a::rest).sum+b = a+n+1 := by simp [n]; omega
    rw [he]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    dsimp [c]
    push_cast
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have htot : ((a+n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hn,htot]

end Erdos287GapTheory.Maynard
