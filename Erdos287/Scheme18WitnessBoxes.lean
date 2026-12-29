import Erdos287.Scheme18MeshTypes
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

variable {k : ℕ}

def boxMass (X j i : ℕ) (b : Tuple) :=
  ∑ v ∈ live X i with key (meshCut X j) v = b, weight X v

def boxKernel (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (α t : ℝ) (j : ℕ) (b : Tuple) (r : ℕ) :=
  ∑ i ∈ interior X j, ∑ w ∈ V,
    if active B P α t X i w r then g w * boxMass X j i b else 0

theorem mass_by_box {X j i : ℕ} (hi : i ∈ interior X j) :
    ∑ b ∈ boxes X j, boxMass X j i b = hb X (i+1) := by
  have h : ∀ v ∈ live X i, key (meshCut X j) v ∈ boxes X j :=
    fun v hv => mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hv⟩
  unfold boxMass
  rw [sum_fiberwise_of_maps_to h,hb_tuple_sum,live,sum_filter]
  exact sum_congr rfl fun v _ => by split <;> simp_all

theorem trimmed_boxes (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) :
    trimmed B P X V g β f α t j =
      (∑ b ∈ boxes X j, ∑ r ∈ Icc 1 ⌊level β X⌋₊,
        f r * boxKernel B P X V g α t j b r) - mainTerm B P X V g β f α t := by
  rw [trimmed_interior]
  congr 1
  simp_rw [boxKernel,mul_sum]
  rw [sum_comm (s:=boxes X j)]
  symm
  conv_lhs =>
    arg 2; ext r; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [entry_expansion,sum_comm (s:=V)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : active B P α t X i w r
  · simp only [if_pos h,←mul_sum,mass_by_box hi];ring
  · simp [h]

end
end Erdos287.Scheme18Witness

