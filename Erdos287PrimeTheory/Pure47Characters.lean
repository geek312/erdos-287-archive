import Erdos287PrimeTheory.Pure47Rows
import Erdos287PrimeTheory.DirectionOne.Characters

/-! Character sums with a fixed coprimality mask on ordered rough prime rows. -/
open Finset Filter Erdos287PrimeTheory.Chen
open scoped Classical Topology
namespace Erdos287PrimeTheory.Pure47
noncomputable section

def rowPrincipalMass (N q : ℕ) : ℝ :=
  ∑ a ∈ rows N, if (a.1*a.2).Coprime q then
    (((rowPrimes N a).filter (fun v => v.Coprime q)).card : ℝ) else 0

def rowCharacterSum (N m : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ a ∈ rows N, if (a.1*a.2).Coprime m then
    χ ((a.1*a.2 : ℕ) : ZMod d) *
      ∑ v ∈ rowPrimes N a, if v.Coprime m then χ (v : ZMod d) else 0 else 0

def primitiveMass (N m d : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1),
    ‖rowCharacterSum N m χ‖

theorem primitiveMass_nonneg (N m d : ℕ) : 0 ≤ primitiveMass N m d :=
  sum_nonneg fun _ _ => norm_nonneg _


end
end Erdos287PrimeTheory.Pure47
