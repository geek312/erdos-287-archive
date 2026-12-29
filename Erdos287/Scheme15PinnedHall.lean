import Erdos287.Scheme15PinCounterexample

/-! An exact converse to the pinned capacity obstruction when
each surviving pattern covers at most one edge, with unavailable
endpoints discarded before the Hall test. -/
namespace Erdos287.Scheme15Pin
open Finset Scheme14Cycles

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]

def availableRows (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (e : E) :=
  (rows e).filter (fun p => ∃ U ∈ allowed p, site e p ∈ U)

variable {rows : E → Finset P} {site : E → P → S}
    {options : P → Finset (Finset S)} {pins : P → Finset S}

/-- On a family of residual edges where each row has unit capacity
the Hall test on the available endpoints is both necessary and sufficient. -/
theorem pinned_hall_iff [Finite E]
    (compatible : ∀ p, ∃ U ∈ options p, pins p ⊆ U)
    (unit : ∀ p, ∀ U ∈ prune options pins p,
      ∀ e e' : E, p ∈ rows e → site e p ∈ U → p ∈ rows e' → site e' p ∈ U → e = e') :
    Realizable rows site (prune options pins) ↔
      ∀ F : Finset E, F.card ≤ (F.biUnion (availableRows rows site (prune options pins))).card := by
  classical
  let filtered := availableRows rows site (prune options pins)
  have any (p : P) : (prune options pins p).Nonempty := by
    obtain ⟨U,h⟩ := compatible p
    exact ⟨U,mem_filter.mpr h⟩
  constructor
  · rintro ⟨f,admissible,cover⟩
    choose a inc ok using cover
    have inj : Function.Injective a := by
      intro e e' eq
      have l := inc e
      have s := ok e
      rw [eq] at l s
      exact unit _ _ (admissible _) _ _ l s (inc e') (ok e')
    refine (Finset.all_card_le_biUnion_card_iff_existsInjective' filtered).mpr ⟨a,inj,?_⟩
    exact fun e => mem_filter.mpr ⟨inc e,_,admissible _,ok e⟩
  · intro cond
    obtain ⟨a,inj,h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' filtered).mp cond
    exact of_assignment any a inj (fun e => (mem_filter.mp (h e)).1)
      (fun e => (mem_filter.mp (h e)).2)

end Erdos287.Scheme15Pin
