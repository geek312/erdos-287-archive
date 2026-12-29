import ChenTheorem.Lemma9.LinearSieve.Rosser
import Erdos287PrimeTheory.Sieve.RosserBasics

/-! Identification of the non-strict cubic gate with the strict stopped
polynomial. An integral prefix product cannot fall between floor D and
floor D + 1/2. The initial lower root must be above its stopping boundary. -/

open Finset Chen.LinearSieve
open scoped Classical

namespace Erdos287PrimeTheory.ContinuousRosser
noncomputable section

def strictLevel (D : ℝ) : ℝ := (⌊D⌋₊ : ℝ) + 1 / 2

/-- Descending list with exclusive upper cutoff, retaining only elements of P. -/
def descending (P : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | z + 1 => if z ∈ P then z :: descending P z else descending P z

private theorem gate_iff {D : ℝ} (hD : 0 ≤ D) {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    (p : ℝ) ^ 3 ≤ D / b ↔ (p : ℝ) ^ 2 < strictLevel D / b / p := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ b0, lt_div_iff₀ p0, lt_div_iff₀ b0]
  rw [show (p : ℝ) ^ 2 * p * b = ((p ^ 3 * b : ℕ) : ℝ) by push_cast; ring,
    show (p : ℝ) ^ 3 * b = ((p ^ 3 * b : ℕ) : ℝ) by push_cast; rfl,
    ← Nat.le_floor_iff hD]
  unfold strictLevel
  constructor
  · intro h
    have hr : ((p ^ 3 * b : ℕ) : ℝ) ≤ ⌊D⌋₊ := by exact_mod_cast h
    linarith
  · intro h
    by_contra!
    have hr : ((⌊D⌋₊ : ℕ) : ℝ) + 1 ≤ ((p ^ 3 * b : ℕ) : ℝ) := by
      exact_mod_cast (show ⌊D⌋₊ + 1 ≤ p ^ 3 * b by omega)
    linarith

private theorem rosser_step (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) (u : Bool) (L : ℝ)
    (h : u = false → ((z : ℝ) + 1) ^ 2 < L) :
    rosserEval P g (z + 1) u L = rosserEval P g z u L -
      (if z ∈ P then g z * rosserEval P g z (!u) (L / z) else 0) := by
  have h₁ : ¬ (u = false ∧ L ≤ ((z + 1 : ℕ) : ℝ) ^ 2) := by
    intro hh
    exact (not_le.mpr (h hh.1)) (by simpa using hh.2)
  have h₂ : ¬ (u = false ∧ L ≤ (z : ℝ) ^ 2) := by
    intro hh
    nlinarith [h hh.1, hh.2, Nat.cast_nonneg (α := ℝ) z]
  conv_lhs => rw [rosserEval, if_neg h₁]
  conv_rhs => lhs; rw [rosserEval, if_neg h₂]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  ring

/-- The actual finite polynomial with the campaign's weak cubic gate agrees
exactly with the strict Rosser polynomial evaluated at the half-integer
level. b records the product of the primes already selected. -/
theorem eval_eq_strict (P : Finset ℕ) (g : ℕ → ℝ) (hP : ∀ p ∈ P, 0 < p)
    {D : ℝ} (hD : 0 ≤ D) (z : ℕ) (u : Bool) (b : ℕ) (hb : 0 < b)
    (hactive : u = false → (z : ℝ) ^ 2 < strictLevel D / b) :
    eval g (descending P z) u (D / b) = rosserEval P g z u (strictLevel D / b) := by
  induction z generalizing u b with
  | zero =>
    rw [rosserEval, if_neg (by rintro ⟨hu, hs⟩; exact (not_le.mpr (hactive hu)) hs)]
    simp [eval, descending]
  | succ z ih =>
    have active : u = false → ((z : ℝ) + 1) ^ 2 < strictLevel D / b := by simpa using hactive
    have prev (hu : u = false) : (z : ℝ) ^ 2 < strictLevel D / b := by
      nlinarith [active hu, Nat.cast_nonneg (α := ℝ) z]
    rw [rosser_step P g z u _ active, descending]
    by_cases hp : z ∈ P
    · simp only [if_pos hp, eval, ih u b hb prev]
      have hbp := Nat.mul_pos hb (hP z hp)
      have eq (x : ℝ) : x / b / z = x / ((b * z : ℕ) : ℝ) := by push_cast; ring
      cases u with
      | false =>
        simp only [Bool.not_false, true_or, if_true]
        rw [eq, eq, ih true _ hbp (by simp)]
      | true =>
        simp only [Bool.not_true, Bool.true_eq_false, false_or]
        by_cases gate : (z : ℝ) ^ 3 ≤ D / b
        · have h := (gate_iff hD hb (hP z hp)).mp gate
          rw [if_pos gate, eq, eq, ih false _ hbp (fun _ => by rwa [← eq])]
        · have h := not_lt.mp (mt (gate_iff hD hb (hP z hp)).mpr gate)
          rw [if_neg gate, rosserEval_lower, if_pos h, mul_zero]
    · simp only [if_neg hp, sub_zero]
      exact ih u b hb prev

theorem euler_descending (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) :
    euler g (descending P z) = sieveProduct P g z := by
  induction z with
  | zero => simp [descending, euler, sieveProduct]
  | succ z ih =>
    unfold sieveProduct at ih ⊢
    rw [prod_range_succ, descending]
    by_cases hp : z ∈ P
    · simp only [if_pos hp, euler, List.map_cons, List.prod_cons]
      change (1 - g z) * euler g (descending P z) = _
      rw [ih, mul_comm]
    · simp [hp, ih]

end
end Erdos287PrimeTheory.ContinuousRosser
