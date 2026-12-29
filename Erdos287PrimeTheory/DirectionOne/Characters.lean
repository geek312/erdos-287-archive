import Erdos287PrimeTheory.SwitchedRows

/-! Character sums over the actual dyadic switched rows. -/
namespace Erdos287PrimeTheory.Chen
open Finset
open scoped Classical
noncomputable section

def rowPrimes (N : ℕ) (a : ℕ × ℕ) : Finset ℕ :=
  (range (2*N)).filter fun v =>
    v.Prime ∧ a.2 ≤ v ∧ N ≤ a.1*a.2*v ∧ a.1*a.2*v < 2*N

def principalMass (N q : ℕ) : ℝ :=
  ∑ a ∈ switchRows N, if (a.1*a.2).Coprime q then
    (((rowPrimes N a).filter (fun v => v.Coprime q)).card : ℝ) else 0

def maskedSwitchedSum (N m : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ a ∈ switchRows N, if (a.1*a.2).Coprime m then
    χ ((a.1*a.2 : ℕ) : ZMod d) *
      ∑ v ∈ rowPrimes N a, if v.Coprime m then χ (v : ZMod d) else 0 else 0

def maskedPrimitiveMass (N m d : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
    ‖maskedSwitchedSum N m χ‖

theorem maskedPrimitiveMass_nonneg (N m d : ℕ) : 0 ≤ maskedPrimitiveMass N m d :=
  sum_nonneg fun _ _ => norm_nonneg _

end
end Erdos287PrimeTheory.Chen
