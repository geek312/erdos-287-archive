import Erdos287GapTheory.Certificates.AnalyticCertificate

namespace Erdos287GapTheory.Maynard
open Finset

/-- Exact marginal of a basis polynomial in the final simplex coordinate. -/
theorem basis_marginal (a b : ℕ) {u : ℝ} (hu : 0 ≤ u) (v : ℂ) :
    (∫ x in 0..u, ((u : ℂ)-x)^a * ((x : ℂ)^2+v)^b) =
    ∑ j ∈ range (b+1), (b.choose j : ℂ) * v^(b-j) * (u : ℂ)^(2*j+a+1) *
      (((2*j).factorial : ℂ)*a.factorial / ((2*j+a+1).factorial : ℂ)) := by
  let f := fun j (x : ℝ) => ((x : ℂ)^(2*j)*((u : ℂ)-x)^a) * ((b.choose j : ℂ)*v^(b-j))
  have he (x : ℝ) : ((u : ℂ)-x)^a * ((x : ℂ)^2+v)^b = ∑ j ∈ range (b+1), f j x := by
    rw [add_pow,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [← pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f:=f) (fun j _ => (by
    dsimp [f]; fun_prop : Continuous (f j)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j _
  dsimp [f]
  rw [intervalIntegral.integral_mul_const,beta_slice _ _ hu]
  ring

/-- Normalized integral of a polynomial square, by bilinearity and the
iterated integrals of the basis monomials. -/
noncomputable def analyticMass (k : ℕ) (p : List Term) : ℂ :=
  (p.map fun t => (p.map fun u =>
    ((t.2.2*u.2.2 : ℤ) : ℂ) *
    ((k.factorial : ℂ)*powerMoment k (t.1+u.1) (t.2.1+u.2.1) 1)).sum).sum

private theorem sum_cast_scaled {α : Type} (l : List α) (f : α → ℤ) (g : α → ℂ) (c : ℂ)
    (h : ∀ t ∈ l, (f t : ℂ) = g t*c) :
    (((l.map f).sum : ℤ) : ℂ) = (l.map g).sum*c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem integral_from_table (k d : ℕ) (p : List Term) (T : List (List ℤ))
    (hp : ∀ t ∈ p, t.1+2*t.2.1 ≤ d) (ht : momentTable k (2*d) = T)
    (h : ∀ a b, a+2*b ≤ 2*d →
      (((T[b]!)[a]! : ℤ) : ℂ) / (commonDen k (2*d) : ℂ) =
      (k.factorial : ℂ)*powerMoment k a b 1) :
    (normalizedEnergy k d p : ℂ) = analyticMass k p := by
  have hd : commonDen k (2*d) ≠ 0 := by simp [commonDen]
  have hc : (commonDen k (2*d) : ℂ) ≠ 0 := by exact_mod_cast hd
  unfold normalizedEnergy
  rw [ht]
  push_cast
  apply (div_eq_iff hc).mpr
  unfold innerMass analyticMass
  apply sum_cast_scaled
  intro t htp
  apply sum_cast_scaled
  intro u hup
  have he := (div_eq_iff hc).mp (h (t.1+u.1) (t.2.1+u.2.1)
    (by have := hp t htp; have := hp u hup; omega))
  push_cast
  rw [he]
  ring

theorem witness_integral_I : analyticMass dimension witness = (normI : ℂ) := by
  rw [← evaluate_I]
  symm
  exact integral_from_table dimension degree witness tableI
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp supported t ht))
    table_eq_I (fun _ _ => analytic_table_I)

theorem witness_integral_J :
    (dimension : ℂ)^2 * analyticMass (dimension-1) marginal / ((degree+1).factorial : ℂ)^2 =
    (normJ : ℂ) := by
  have hm : marginal.all (fun t => t.1+2*t.2.1 ≤ degree+1) = true := by decide +kernel
  have ht := integral_from_table (dimension-1) (degree+1) marginal tableJ
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hm t ht)) table_eq_J
    (fun _ _ => analytic_table_J)
  rw [← evaluate_J,normalizedPrimeEnergy,integrate_witness,← ht]
  push_cast
  rfl
theorem sieve_integral_inequality :
    (41/10 : ℝ) * (analyticMass dimension witness).re <
    ((dimension : ℂ)^2 * analyticMass (dimension-1) marginal / ((degree+1).factorial : ℂ)^2).re := by
  rw [witness_integral_I,witness_integral_J]
  simp only [Complex.ratCast_re]
  have hh : (((41/10 : ℚ)*normI : ℚ) : ℝ) < (normJ : ℝ) := Rat.cast_lt.mpr positive_direction.2
  push_cast at hh
  exact hh

end Erdos287GapTheory.Maynard
