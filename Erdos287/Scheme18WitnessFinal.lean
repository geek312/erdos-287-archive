import Erdos287.Scheme18SquarePairs
import Erdos287.Scheme18SquareVariance
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}


attribute [local instance] Separated.inst

/-- Complete finite expansion before treating either type analytically. -/
theorem trimmed_occurrences {k : ℕ} (B : Sites (Fin k) → ℕ) (P : ℕ)
    {β α t : ℝ} (p : Strip β α t) (J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (q ξ : ℝ), Domain β α t q ξ →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ), MainWeight (level β X) f →
      ∃ (c : Tuple → ℝ)
        (D : ∀ b, Separated (level (β-c b) X) (level (c b) X) f 0 ⌊level β X⌋₊),
        (∀ b ∈ boxes X J, splitLevel β α t ξ X J b (c b)) ∧
        (↑(trimmed B P X V g β f α t J):ℂ) =
          (∑ b ∈ boxes X J, ∑ l, ∑ h,
            ∑ z ∈ occurrences B P X ⌊level β X⌋₊ V α t J b, summand X (D b) g l h z) -
            mainTerm B P X V g β f α t := by
  filter_upwards [witness_disintegration B P p J] with X result
  intro q ξ d V g f main
  obtain ⟨c,D,s,e⟩ := result q ξ d V g f main
  refine ⟨c,D,s,?_⟩
  simp_rw [expansion_occurrences] at e
  exact e

end
end Erdos287.Scheme18Witness

