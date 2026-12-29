import Erdos287.Scheme14Cycles

/-! A pattern can cover several edges of a connected component. The
necessary bound is the sum of the row capacities after imposing the pins. -/
namespace Erdos287.Scheme15Pin
open Finset Scheme14Cycles

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]

def prune (options : P → Finset (Finset S)) (pins : P → Finset S) (p : P) :=
  (options p).filter (pins p ⊆ ·)

def hits (rows : E → Finset P) (site : E → P → S)
    (F : Finset E) (p : P) (U : Finset S) :=
  F.filter (fun e => p ∈ rows e ∧ site e p ∈ U)

def capacity (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (F : Finset E) (p : P) :=
  (allowed p).sup (fun U => (hits rows site F p U).card)

/-- The edges of F still require a choice. No endpoint is included
in every surviving pattern of its row. -/
def Free (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (F : Finset E) : Prop :=
  ∀ e ∈ F, ∀ p ∈ rows e, ∃ U ∈ allowed p, site e p ∉ U

def multiRows (rows : E → Finset P) (allowed : P → Finset (Finset S)) (F : Finset E) :=
  (F.biUnion rows).filter (fun p => 1 < (allowed p).card)

variable {rows : E → Finset P} {site : E → P → S}
    {options allowed : P → Finset (Finset S)} {pins : P → Finset S} {F : Finset E}

/-- For every subfamily of edges the capacity bound is necessary. -/
theorem capacity_bound (ok : Realizable rows site allowed) (F : Finset E) :
    F.card ≤ ∑ p ∈ F.biUnion rows, capacity rows site allowed F p := by
  classical
  obtain ⟨f,s,h⟩ := ok
  have sub : F ⊆ (F.biUnion rows).biUnion (fun p => hits rows site F p (f p)) := by
    intro e he
    obtain ⟨p,hp,hit⟩ := h e
    exact mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨e,he,hp⟩,mem_filter.mpr ⟨he,hp,hit⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun p _ => Finset.le_sup (f := fun U => (hits rows site F p U).card) (s p)))

theorem pinned_hall_obstruction
    (bad : (∃ p, ¬ ∃ U ∈ options p, pins p ⊆ U) ∨
      ∃ F : Finset E, (∑ p ∈ F.biUnion rows, capacity rows site (prune options pins) F p) < F.card) :
    ¬ Realizable rows site (prune options pins) := by
  intro ok
  rcases bad with ⟨p,hp⟩ | ⟨F,hF⟩
  · obtain ⟨f,sel,_⟩ := ok
    exact hp ⟨f p,mem_filter.mp (sel p)⟩
  · exact hF.not_ge (capacity_bound ok F)

/-- A singleton row cannot contribute to an edge with no forced endpoint. -/
theorem free_capacity (free : Free rows site allowed F) :
    (∑ p ∈ F.biUnion rows, capacity rows site allowed F p) =
      ∑ p ∈ multiRows rows allowed F, capacity rows site allowed F p := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hno
  have bound : (allowed p).card ≤ 1 := le_of_not_gt (fun h => hno (mem_filter.mpr ⟨hp,h⟩))
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro U hu
  apply le_of_eq
  rw [Finset.card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro e he
  obtain ⟨hf,hr,hs⟩ := mem_filter.mp he
  obtain ⟨T,ht,ns⟩ := free e hf p hr
  exact ns ((Finset.card_le_one.mp bound U hu T ht) ▸ hs)

/-- Counting rows instead of capacities is justified when no surviving
pattern hits two edges of the subfamily simultaneously. -/
theorem multi_row_obstruction (free : Free rows site (prune options pins) F)
    (single : ∀ p ∈ multiRows rows (prune options pins) F,
      ∀ U ∈ prune options pins p, (hits rows site F p U).card ≤ 1)
    (excess : (multiRows rows (prune options pins) F).card < F.card) :
    ¬ Realizable rows site (prune options pins) := by
  apply pinned_hall_obstruction
  right
  refine ⟨F,?_⟩
  rw [free_capacity free]
  apply lt_of_le_of_lt _ excess
  calc
    _ ≤ ∑ _ ∈ multiRows rows (prune options pins) F, 1 :=
      sum_le_sum fun p hp => Finset.sup_le (single p hp)
    _ = _ := by simp

end Erdos287.Scheme15Pin
