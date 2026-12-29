import Erdos287.Scheme18HyperResolution
import Erdos287.Scheme17MITMJoint

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

def jointRows (_ : Unit) : Finset ℕ := {39375629,41250659}

def jointSite (_ : Unit) (q : ℕ) := if q = 39375629 then 22 else 21

def jointOptions (q : ℕ) :=
  prune (fun p => arithOptions 622685585 1692429854 p)
    (fun p => if p = 39375629 then {18,20} else {22}) q

/-- One simultaneous round at the hinge of the seven-label certificate.
The two original support tests are reused with their original pins. -/
theorem hyper_joint_round :
    hyperReduce jointRows jointSite jointOptions 41250659 = ∅ := by
  have b : Ban jointOptions 39375629 {18,20,22} := by
    intro U h
    exact Scheme17MITM.joint_triple_minimal.1 U (arith_mem.mp (mem_filter.mp h).1)
  have pins : ∀ U ∈ jointOptions 39375629,
      ({18,20,22} : Finset ℕ).erase (jointSite () 39375629) ⊆ U := by
    intro U h
    have sub : ({18,20}:Finset ℕ) ⊆ U := (mem_filter.mp h).2
    exact Subset.trans (by decide) sub
  have f := (hyper_unit_propagation (show jointRows () = {39375629,41250659} from rfl)
    b (by decide : jointSite () 39375629 ∈ ({18,20,22}:Finset ℕ)) pins).2.2
  apply eq_empty_iff_forall_notMem.mpr
  intro U u
  have k := (mem_filter.mp u).1
  have x : 21 ∈ U := f U u
  have y : ({22}:Finset ℕ) ⊆ U := (mem_filter.mp k).2
  exact Scheme17MITM.joint_pair_minimal.1 U (arith_mem.mp (mem_filter.mp k).1)
    (insert_subset_iff.mpr ⟨x,y⟩)

theorem hyper_joint_obstruction : ¬ Realizable jointRows jointSite jointOptions := by
  intro h
  obtain ⟨_,u,_⟩ := hyper_reduce_iff.mpr h
  have v := u 41250659
  rw [hyper_joint_round] at v
  exact notMem_empty _ v

end
end Erdos287.Scheme18Global

