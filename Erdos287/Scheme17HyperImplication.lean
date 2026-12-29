import Erdos287.Scheme16ComponentExample

namespace Erdos287.Scheme17Hyper
open Finset Scheme14Cycles Scheme15Pin Scheme16Component
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000


variable {E P S : Type*} [DecidableEq P]

/-- Literals identify actual sites, including those serving several edges.
If x is selected and conflicts with p's endpoint of e, its other endpoint
y is mandatory. -/
def Arrow (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) (x y : P × S) : Prop :=
  ∃ e, rows e = {x.1,y.1} ∧ y.2 = site e y.1 ∧
    ∀ U ∈ a x.1, x.2 ∈ U → site e x.1 ∉ U

abbrev Reaches (rows : E → Finset P) (site : E → P → S) (a : P → Finset (Finset S)) :=
  Relation.ReflTransGen (Arrow rows site a)

/-- A closure can fail because one literal is impossible, two are
in conflict, or a still larger forced set is incompatible. -/
def Dead (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) (x : P × S) : Prop :=
  ∃ p, ∀ U ∈ a p, ¬ ∀ s, Reaches rows site a x (p,s) → s ∈ U

def reduce (rows : E → Finset P) (site : E → P → S) (a : P → Finset (Finset S))
    (p : P) := (a p).filter fun U => ∀ s ∈ U, ¬ Dead rows site a (p,s)

variable {rows : E → Finset P} {site : E → P → S}
    {a : P → Finset (Finset S)} {f : P → Finset S} {x y : P × S}

theorem edge_implication {e g : E} {p q : P} (h : rows g = {p,q})
    (fail : ∀ U ∈ a p, site e p ∈ U → site g p ∉ U) :
    Arrow rows site a (p,site e p) (q,site g q) := ⟨g,h,rfl,fail⟩

theorem arrow_sound (ok : ∀ p, f p ∈ a p)
    (all : ∀ e, ∃ p ∈ rows e, site e p ∈ f p)
    (h : Arrow rows site a x y) (lx : x.2 ∈ f x.1) : y.2 ∈ f y.1 := by
  obtain ⟨e,h,eq,g⟩ := h
  obtain ⟨p,hp,t⟩ := all e
  rw [h,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact (g _ (ok _) lx t).elim
  · rw [eq];exact t

theorem transitive_sound (ok : ∀ p, f p ∈ a p)
    (all : ∀ e, ∃ p ∈ rows e, site e p ∈ f p)
    (h : Reaches rows site a x y) (lx : x.2 ∈ f x.1) : y.2 ∈ f y.1 := by
  induction h with
  | refl => exact lx
  | tail _ r ih => exact arrow_sound ok all r ih

theorem empty_prunes {p : P} {s : S} (h : Reaches rows site a x (p,s))
    (no : ∀ U ∈ a p, s ∉ U) : Dead rows site a x :=
  ⟨p,fun U hU holds => no U hU (holds s h)⟩

theorem conflict_prunes {p : P} {s t : S} (hs : Reaches rows site a x (p,s))
    (ht : Reaches rows site a x (p,t)) (no : ∀ U ∈ a p, s ∈ U → t ∉ U) :
    Dead rows site a x :=
  ⟨p,fun U hU holds => no U hU (holds s hs) (holds t ht)⟩

theorem impossible_site (ok : ∀ p, f p ∈ a p)
    (all : ∀ e, ∃ p ∈ rows e, site e p ∈ f p)
    (bad : Dead rows site a x) : x.2 ∉ f x.1 := by
  intro lx
  obtain ⟨p,u⟩ := bad
  exact u _ (ok p) (fun _ h => transitive_sound ok all h lx)

theorem implication_pruning :
    Realizable rows site (reduce rows site a) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f,ok,all⟩
    exact ⟨f,fun p => (mem_filter.mp (ok p)).1,all⟩
  rintro ⟨f,ok,all⟩
  exact ⟨f,fun p => mem_filter.mpr ⟨ok p,fun s h bad => impossible_site ok all bad h⟩,all⟩

theorem repeated_pruning (n : ℕ) :
    Realizable rows site ((reduce rows site)^[n] a) ↔ Realizable rows site a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',implication_pruning,ih]

end
end Erdos287.Scheme17Hyper

