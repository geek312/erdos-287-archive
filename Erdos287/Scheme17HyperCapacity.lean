import Erdos287.Scheme16ComponentExample

namespace Erdos287.Scheme17Hyper
open Finset Scheme14Cycles Scheme15Pin Scheme16Component
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000


variable {E P S : Type*}

def Valid (V : Finset E) (H : Finset (Finset E)) : Prop :=
  ∀ B ∈ H, B ⊆ V ∧ B.Nonempty

def FreeSet (H : Finset (Finset E)) (I : Finset E) : Prop :=
  ∀ B ∈ H, ¬ B ⊆ I

def Transversal (H : Finset (Finset E)) (T : Finset E) : Prop :=
  ∀ B ∈ H, ∃ e ∈ B, e ∈ T

def independence (V : Finset E) (H : Finset (Finset E)) :=
  (V.powerset.filter (FreeSet H)).sup Finset.card

def transversalNumber (V : Finset E) (H : Finset (Finset E)) :=
  sInf {n : ℕ | ∃ T ⊆ V, Transversal H T ∧ T.card = n}

variable {V : Finset E} {H : Finset (Finset E)}

theorem minimum (h : Valid V H) :
    ∃ T ⊆ V, Transversal H T ∧ T.card = transversalNumber V H := by
  refine Nat.sInf_mem (s:={n : ℕ | ∃ T ⊆ V, Transversal H T ∧ T.card = n}) ?_
  refine ⟨V.card,V,Subset.refl _,?_,rfl⟩
  intro B hb
  obtain ⟨e,he⟩ := (h B hb).2
  exact ⟨e,he,(h B hb).1 he⟩

theorem hypergraph_identity (h : Valid V H) :
    independence V H + transversalNumber V H = V.card := by
  obtain ⟨T,t,u,te⟩ := minimum h
  apply le_antisymm
  · have z : (V.powerset.filter (FreeSet H)).Nonempty := by
      refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
      intro B hb bad
      obtain ⟨e,he⟩ := (h B hb).2
      exact notMem_empty _ (bad he)
    obtain ⟨I,hi,e⟩ := exists_mem_eq_sup _ z Finset.card
    obtain ⟨i,g⟩ := mem_filter.mp hi
    have v : Transversal H (V \ I) := by
      intro B hb
      obtain ⟨x,xb,xi⟩ := not_subset.mp (g B hb)
      exact ⟨x,xb,mem_sdiff.mpr ⟨(h B hb).1 xb,xi⟩⟩
    have a : transversalNumber V H ≤ (V \ I).card :=
      Nat.sInf_le (show (V \ I).card ∈ {n : ℕ | ∃ T ⊆ V, Transversal H T ∧ T.card = n}
        from ⟨_,sdiff_subset,v,rfl⟩)
    rw [card_sdiff_of_subset (mem_powerset.mp i)] at a
    have c := card_le_card (mem_powerset.mp i)
    unfold independence
    rw [e]
    omega
  · have f : FreeSet H (V \ T) := by
      intro B hb bad
      obtain ⟨e,b,k⟩ := u B hb
      exact (mem_sdiff.mp (bad b)).2 k
    have a : (V \ T).card ≤ independence V H :=
      Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,f⟩)
    rw [card_sdiff_of_subset t] at a
    omega

variable [DecidableEq P] [DecidableEq S]

def Incompatible (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (D : Finset E) (p : P) (H : Finset (Finset E)) : Prop :=
  ∀ U ∈ allowed p, FreeSet H (hits rows site D p U)

variable {rows : E → Finset P} {site : E → P → S} {allowed : P → Finset (Finset S)}
    {D : Finset E} {p : P}

theorem capacity_hypergraph (h : Valid (vertices rows D p) H)
    (g : Incompatible rows site allowed D p H) :
    capacity rows site allowed D p ≤ independence (vertices rows D p) H ∧
    independence (vertices rows D p) H = (vertices rows D p).card -
      transversalNumber (vertices rows D p) H := by
  refine ⟨?_,by have := hypergraph_identity h; omega⟩
  apply Finset.sup_le
  intro U hu
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr
    ⟨mem_powerset.mpr (fun e he => mem_filter.mpr
      ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩),g U hu⟩)

/-- At 99 one forbidden triple suffices, while all three pairs are compatible. -/
theorem triple_99 :
    let r := fun _ : ℕ => ({11}:Finset ℕ)
    let s := fun (i : ℕ) (_ : ℕ) => i
    let a := prune (fun q => arithOptions 33 99 q) (fun _ => {7})
    let D := ({5,6,9} : Finset ℕ)
    capacity r s a D 11 = 2 ∧ Independent s a 11 D ∧ 3 ≤ alpha r s a D 11 ∧
      Incompatible r s a D 11 {D} ∧ independence D {D} = 2 ∧ transversalNumber D {D} = 1 := by
  intro r s a D
  obtain ⟨c,i,h⟩ := triple_gap
  have size : D.card = 3 := by decide
  have vv : vertices r D 11 = D := by simp [vertices,r]
  have g : Incompatible r s a D 11 {D} := by
    intro U hu B hb sub
    rw [mem_singleton.mp hb] at sub
    have z : D.card ≤ capacity r s a D 11 := (card_le_card sub).trans
      (Finset.le_sup (f:=fun U => (hits r s D 11 U).card) hu)
    rw [size,c] at z
    omega
  have valid : Valid D {D} := by
    intro B hb
    rw [mem_singleton.mp hb]
    exact ⟨Subset.refl _,card_pos.mp (by omega)⟩
  have low : 2 ≤ independence D {D} := by
    rw [←vv] at valid ⊢
    exact c.symm.le.trans (capacity_hypergraph valid g).1
  have sum := hypergraph_identity valid
  obtain ⟨T,_,u,e⟩ := minimum valid
  obtain ⟨z,_,t⟩ := u D (mem_singleton_self _)
  have := card_pos.mpr (show T.Nonempty from ⟨z,t⟩)
  exact ⟨c,i,h,g,by omega,by omega⟩

end
end Erdos287.Scheme17Hyper

