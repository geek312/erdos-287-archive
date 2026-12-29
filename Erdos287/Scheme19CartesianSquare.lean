import Erdos287.Scheme19CartesianTransfer
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

abbrev ModeLabel := (ℕ × ℕ) × Tuple × (ℕ × ℕ)

def labels (U X j : ℕ) (b : Tuple) (V : Finset (ℕ × ℕ)) : Finset ModeLabel :=
  (Icc 1 U ×ˢ Icc 1 U) ×ˢ (cartesian X j b ×ˢ V)

def outerKey (C : ℕ) (G : Finset (Fin 8)) (z : ModeLabel) : Outer :=
  (z.2.2,z.1.2, C*∏ i ∈ Gᶜ, z.2.1 i)

def outside (g : (ℕ × ℕ) → ℝ) (y : ℕ → ℂ) (o : Outer) : ℂ := g o.1*y o.2.1

def inside (B : Sites (Fin k) → ℕ) (P X : ℕ) (α t : ℝ)
    (x : ℕ → ℂ) (z : ModeLabel) : ℂ :=
  x z.1.1 * centeredAt B P X α t (∏ i, z.2.1 i) z.2.2 (z.1.1*z.1.2) *
    Scheme18Witness.weight X z.2.1

theorem mode_decomp (U C : ℕ) (b : Tuple) (G : Finset (Fin 8)) (x y : ℕ → ℂ) :
    mode B P X V g α t j b U x y =
      ∑ z ∈ labels U X j b V, outside g y (outerKey C G z) * inside B P X α t x z := by
  simp only [mode,cellKernel,sum_product,labels,Complex.ofReal_sum,mul_sum,Complex.ofReal_mul,
    outside,outerKey,inside]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem mode_outer_square (U C : ℕ) (b : Tuple) (G : Finset (Fin 8)) (x y : ℕ → ℂ) :
    let T := labels U X j b V
    let K := outerKey C G
    ‖mode B P X V g α t j b U x y‖^2 ≤
      (∑ o ∈ T.image K, ‖outside g y o‖^2) *
        ∑ p ∈ pairs T K, cross (inside B P X α t x) p := by
  dsimp only
  rw [mode_decomp U C b G]
  exact outer_square _ _ _ _


end
end Erdos287.Scheme19Rect
