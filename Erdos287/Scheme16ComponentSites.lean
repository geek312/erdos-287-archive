import Erdos287.Scheme16ComponentFractional
import Erdos287.Scheme16ComponentPropagation

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin
noncomputable section
set_option maxHeartbeats 1000000

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]

def endpoints (rows : E → Finset P) (site : E → P → S) (D : Finset E) (p : P) :=
  (vertices rows D p).image (fun e => site e p)

def siteAlpha (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (D : Finset E) (p : P) :=
  alpha (fun _ => {p}) (fun i _ => i) allowed (endpoints rows site D p) p

variable {rows : E → Finset P} {site : E → P → S}
    {options allowed : P → Finset (Finset S)} {pins : P → Finset S} {D : Finset E} {p : P}

theorem capacity_le_site_alpha
    (unique : Set.InjOn (fun e => site e p) (vertices rows D p : Set E)) :
    capacity rows site allowed D p ≤ siteAlpha rows site allowed D p := by
  classical
  refine le_trans ?_ capacity_le_alpha
  apply Finset.sup_le
  intro U hu
  have sub : hits rows site D p U ⊆ vertices rows D p := fun e he =>
    mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩
  have v : (hits rows site D p U).image (fun e => site e p) ⊆
      hits (fun _ => {p}) (fun i _ => i) (endpoints rows site D p) p U := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,sub he,rfl⟩,mem_singleton_self _,(mem_filter.mp he).2.2⟩
  rw [← card_image_of_injOn (f:=fun e => site e p) (unique.mono sub)]
  exact (card_le_card v).trans (Finset.le_sup
    (f:=fun T => (hits (fun _ => {p}) (fun i _ => i) (endpoints rows site D p) p T).card) hu)

theorem propagated_obstruction [DecidableEq E] (n : ℕ) (F : Finset E)
    (bs : P → Finset (Finset E)) (cost : P → Finset E → ℚ) (w : E → ℚ)
    (nonneg : ∀ e ∈ F, 0 ≤ w e)
    (covers : ∀ p ∈ F.biUnion rows,
      Fractional rows site (propagate rows site D allowed n) F p w (bs p) (cost p))
    (deficit : (∑ p ∈ F.biUnion rows, ∑ B ∈ bs p, cost p B) < ∑ e ∈ F, w e) :
    ¬ Realizable rows site allowed := fun h =>
  weighted_clique_obstruction nonneg bs cost covers deficit ((propagation_iff n).mpr h)

/-- Edges (5,6) and (6,7) can both be met by selecting 6. In the
graph on distinct sites this row has only one vertex. -/
theorem shared_endpoint :
    let r := fun _ : Bool => ({3}:Finset ℕ)
    let s := fun (_ : Bool) (_ : ℕ) => (2:ℕ)
    let a := fun _ : ℕ => ({∅,{2}}:Finset (Finset ℕ))
    Realizable r s a ∧ capacity r s a univ 3 = 2 ∧ (endpoints r s univ 3).card = 1 := by
  intro r s a
  refine ⟨⟨fun _ => {2},?_,?_⟩,?_,?_⟩
  · simp [a]
  · exact fun _ => ⟨3,by simp [r],by simp [s]⟩
  · decide +kernel
  · decide +kernel

end
end Erdos287.Scheme16Component
