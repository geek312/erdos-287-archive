import Erdos287.Scheme16ComponentArithmetic

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin

set_option maxHeartbeats 4000000

theorem triple_gap :
    let r := fun _ : ℕ => ({11}:Finset ℕ)
    let s := fun (i : ℕ) (_ : ℕ) => i
    let a := prune (fun q => arithOptions 33 99 q) (fun _ => {7})
    let D := ({5,6,9} : Finset ℕ)
    capacity r s a D 11 = 2 ∧ Independent s a 11 D ∧ 3 ≤ alpha r s a D 11 := by
  classical
  intro r s a D
  have table : a 11 = ({ {4,7}, {5,7,9}, {4,5,6,7}, {6,7,8,9} } : Finset (Finset ℕ)) := by
    decide +kernel
  have ind : Independent s a 11 D := by
    intro e he f hf c
    have both := c.2
    rw [table] at both
    simp only [D, mem_insert, mem_singleton] at he hf
    rcases he with h|h|h <;> rcases hf with g|g|g <;> subst e <;> subst f <;>
      simp [s] at both
  refine ⟨?_,ind,?_⟩
  · unfold capacity
    rw [table]
    decide +kernel
  · have h : D ∈ (vertices r D 11).powerset.filter (Independent s a 11) :=
      mem_filter.mpr ⟨mem_powerset.mpr (by simp [vertices,r]),ind⟩
    exact (show 3 ≤ D.card by decide).trans (Finset.le_sup (f:=Finset.card) h)

end Erdos287.Scheme16Component
