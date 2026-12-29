import Erdos287.Scheme15PinnedHall

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin
noncomputable section
set_option maxHeartbeats 1000000

variable {E P S : Type*} [DecidableEq E] [DecidableEq P] [DecidableEq S]

/-- Vertices are edge incidences at one row. Distinct incidences can
share an arithmetic site, which makes them compatible together. -/
def vertices (rows : E → Finset P) (D : Finset E) (p : P) :=
  D.filter (fun e => p ∈ rows e)

def Conflict (site : E → P → S) (allowed : P → Finset (Finset S))
    (p : P) (e f : E) : Prop :=
  e ≠ f ∧ ∀ U ∈ allowed p, site e p ∈ U → site f p ∉ U

def Independent (site : E → P → S) (allowed : P → Finset (Finset S))
    (p : P) (I : Finset E) : Prop :=
  ∀ e ∈ I, ∀ f ∈ I, ¬ Conflict site allowed p e f

def Clique (site : E → P → S) (allowed : P → Finset (Finset S))
    (p : P) (B : Finset E) : Prop :=
  ∀ e ∈ B, ∀ f ∈ B, e ≠ f → Conflict site allowed p e f

open scoped Classical in
def alpha (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (D : Finset E) (p : P) :=
  ((vertices rows D p).powerset.filter (Independent site allowed p)).sup Finset.card

def CliqueCover (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (D : Finset E) (p : P)
    (blocks : Finset (Finset E)) : Prop :=
  (∀ B ∈ blocks, Clique site allowed p B) ∧
  (∀ e ∈ vertices rows D p, ∃ B ∈ blocks, e ∈ B)

variable {rows : E → Finset P} {site : E → P → S}
    {options allowed : P → Finset (Finset S)} {pins : P → Finset S} {D : Finset E} {p : P}

omit [DecidableEq E] in
theorem hits_independent {U : Finset S} (h : U ∈ allowed p) :
    Independent site allowed p (hits rows site D p U) := by
  intro e he f hf bad
  exact bad.2 U h (mem_filter.mp he).2.2 (mem_filter.mp hf).2.2

omit [DecidableEq E] in
theorem capacity_le_alpha :
    capacity rows site allowed D p ≤ alpha rows site allowed D p := by
  classical
  apply Finset.sup_le
  intro U h
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr
    ⟨mem_powerset.mpr (fun e he => mem_filter.mpr
      ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩),hits_independent h⟩)

omit [DecidableEq S] in
theorem alpha_le_cliques {blocks : Finset (Finset E)}
    (cover : CliqueCover rows site allowed D p blocks) :
    alpha rows site allowed D p ≤ blocks.card := by
  classical
  apply Finset.sup_le
  intro I hi
  obtain ⟨v,h⟩ := mem_filter.mp hi
  have sel : ∀ e ∈ I, ∃ B ∈ blocks, e ∈ B :=
    fun e he => cover.2 e (mem_powerset.mp v he)
  choose! f bf hit using sel
  apply card_le_card_of_injOn f bf
  intro e he g hg eq
  by_contra ne
  exact h e he g hg (cover.1 _ (bf e he) e (hit e he) g
    (by rw [eq]; exact hit g hg) ne)

theorem component_clique_capacity_obstruction (blocks : P → Finset (Finset E))
    (cover : ∀ p ∈ D.biUnion rows,
      CliqueCover rows site (prune options pins) D p (blocks p))
    (deficit : (∑ p ∈ D.biUnion rows, (blocks p).card) < D.card) :
    ¬ Realizable rows site (prune options pins) := by
  apply pinned_hall_obstruction
  exact Or.inr ⟨D,lt_of_le_of_lt (sum_le_sum fun q hq =>
    capacity_le_alpha.trans (alpha_le_cliques (cover q hq))) deficit⟩

end
end Erdos287.Scheme16Component
