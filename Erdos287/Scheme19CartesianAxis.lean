import Erdos287.Scheme19CartesianSquare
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

abbrev LineLabel := (ℕ × ℕ) × (ℕ × ℕ) × Tuple

def lineLabels (X j : ℕ) (b : Tuple) (U : ℕ) (V : Finset (ℕ × ℕ)) (i : Fin 8) :=
  (Icc 1 U ×ˢ Icc 1 U) ×ˢ (V ×ˢ side X j b ({i}ᶜ))

def lineSites (X j : ℕ) (b : Tuple) (i : Fin 8) :=
  (side X j b {i}).image fun v => v i

def lineTuple (i : Fin 8) (v : Tuple) (m : ℕ) := splice {i} (fun _ => m) v

def cofactor (i : Fin 8) (v : Tuple) := ∏ k ∈ ({i}ᶜ : Finset (Fin 8)), v k

theorem line_product (i : Fin 8) (v : Tuple) (m : ℕ) :
    ∏ k, lineTuple i v m k = m * cofactor i v := by
  simpa [cofactor,lineTuple] using splice_product {i} (fun _ => m) v (fun _ n => n)

theorem line_positive {b : Tuple} {i : Fin 8} {m : ℕ} {v : Tuple}
    (hm : m ∈ lineSites X j b i) (hv : v ∈ side X j b {i}ᶜ) :
    0 < m * cofactor i v := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
  have eq : lineTuple i v (u i) = splice {i} u v := by
    funext k;by_cases h : k = i <;> simp [lineTuple,splice,h]
  rw [←line_product,eq]
  exact prod_pos fun k _ => (cartesian_slice (splice_complete _ hu hv).1 k).1

theorem line_sum (X j : ℕ) (b : Tuple) (i : Fin 8) (F : Tuple → ℂ) :
    ∑ v ∈ cartesian X j b, F v =
      ∑ v ∈ side X j b {i}ᶜ, ∑ m ∈ lineSites X j b i, F (lineTuple i v m) := by
  rw [cartesian_sum {i},sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [lineSites,sum_image]
  · refine sum_congr rfl fun u _ => ?_
    congr 1
    funext k;by_cases h : k = i <;> simp [lineTuple,splice,h]
  · intro u hu z hz eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b',_,rfl⟩ := mem_image.mp hz
    funext k
    by_cases h : k = i
    · subst k;exact eq
    · simp [restrictTuple,h]

def lineWeight (X : ℕ) (g : (ℕ × ℕ) → ℝ) (i : Fin 8)
    (x y : ℕ → ℂ) (z : LineLabel) (m : ℕ) : ℂ :=
  x z.1.1 * y z.1.2 * g z.2.1 * Scheme18Witness.weight X (lineTuple i z.2.2 m)

def lineValue (B : Sites (Fin k) → ℕ) (P X : ℕ) (g : (ℕ × ℕ) → ℝ)
    (α t : ℝ) (j : ℕ) (b : Tuple) (i : Fin 8) (x y : ℕ → ℂ) (z : LineLabel) : ℂ :=
  ∑ m ∈ lineSites X j b i,
    (centeredAt B P X α t (m * cofactor i z.2.2) z.2.1 (z.1.1*z.1.2) : ℂ) *
      lineWeight X g i x y z m

theorem mode_axis (U : ℕ) (b : Tuple) (i : Fin 8) (x y : ℕ → ℂ) :
    mode B P X V g α t j b U x y =
      ∑ z ∈ lineLabels X j b U V i, lineValue B P X g α t j b i x y z := by
  simp only [mode,cellKernel,lineLabels,sum_product,lineValue,lineWeight,Complex.ofReal_sum,mul_sum,
    Complex.ofReal_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [line_sum X j b i]
  refine sum_congr rfl fun v _ => sum_congr rfl fun m _ => ?_
  rw [line_product]
  ring


end
end Erdos287.Scheme19Rect
