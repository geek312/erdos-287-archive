import Mathlib

/-! A local obstruction to covering edges requires more than a cycle
when each incident row can supply its own endpoint. A selected option
is a set of sites in a single row. This model imposes no reciprocal-sum
condition and no consistency constraints between different rows. -/
namespace Erdos287.Scheme14Cycles
open Finset

variable {E P S : Type*}

/-- Each edge must have at least one of its own sites in a selected row option. -/
def Realizable (rows : E → Finset P) (site : E → P → S)
    (options : P → Finset (Finset S)) : Prop :=
  ∃ f : P → Finset S, (∀ p, f p ∈ options p) ∧
    ∀ e, ∃ p ∈ rows e, site e p ∈ f p

variable {rows : E → Finset P} {site : E → P → S} {options : P → Finset (Finset S)}

/-- An injective assignment only needs the assigned endpoint to be possible.
A row with no assigned edge can use an arbitrary admissible option. -/
theorem of_assignment (nonempty : ∀ p, (options p).Nonempty)
    (a : E → P) (inj : Function.Injective a) (incident : ∀ e, a e ∈ rows e)
    (available : ∀ e, ∃ T ∈ options (a e), site e (a e) ∈ T) :
    Realizable rows site options := by
  classical
  have each (p : P) : ∃ T ∈ options p, ∀ e, a e = p → site e p ∈ T := by
    by_cases h : ∃ e, a e = p
    · obtain ⟨e,rfl⟩ := h
      obtain ⟨T,ok,t⟩ := available e
      refine ⟨T,ok,?_⟩
      intro j hj
      rw [inj hj]
      exact t
    · obtain ⟨T,t⟩ := nonempty p
      exact ⟨T,t,fun e he => False.elim (h ⟨e,he⟩)⟩
  choose f ok hit using each
  exact ⟨f,ok,fun e => ⟨a e,incident e,hit _ e rfl⟩⟩

variable [DecidableEq P]

section General

variable [Finite E]

/-- Hall's inequality matches different edges to different rows. Thus no
row is asked to realize two locally possible sites simultaneously. -/
theorem hall_cover (nonempty : ∀ p, (options p).Nonempty)
    (local_ok : ∀ e p, p ∈ rows e → ∃ T ∈ options p, site e p ∈ T)
    (hall : ∀ F : Finset E, F.card ≤ (F.biUnion rows).card) :
    Realizable rows site options := by
  obtain ⟨a,inj,inc⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' rows).mp hall
  exact of_assignment nonempty a inj inc (fun e => local_ok e _ (inc e))

/-- A failed covering with every endpoint locally available contains
a subfamily with strictly more edges than incident rows. -/
theorem obstruction (nonempty : ∀ p, (options p).Nonempty)
    (local_ok : ∀ e p, p ∈ rows e → ∃ T ∈ options p, site e p ∈ T)
    (bad : ¬ Realizable rows site options) :
    ∃ F : Finset E, (F.biUnion rows).card < F.card := by
  by_contra! h
  exact bad (hall_cover nonempty local_ok h)

end General

/-- A pure cycle on distinct vertices can be covered using the initial
endpoint of each directed edge. No right-endpoint condition is needed. -/
theorem pure_cycle {n : ℕ} (v : ZMod n → P) (inj : Function.Injective v)
    {s : ZMod n → P → S} (nonempty : ∀ p, (options p).Nonempty)
    (available : ∀ i, ∃ T ∈ options (v i), s i (v i) ∈ T) :
    Realizable (fun i => {v i,v (i+1)}) s options :=
  of_assignment nonempty v inj (fun _ => mem_insert_self ..) available

end Erdos287.Scheme14Cycles
