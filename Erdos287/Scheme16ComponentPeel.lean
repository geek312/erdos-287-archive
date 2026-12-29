import Erdos287.Scheme16ComponentCapacity

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]
    {rows : E → Finset P} {site : E → P → S}
    {allowed : P → Finset (Finset S)} {D : Finset E}

def remaining (rows : E → Finset P) (D : Finset E) (rank : P → ℕ) (p : P) :=
  (vertices rows D p).filter (fun e => ∀ q ∈ rows e, rank p ≤ rank q)

/-- A simultaneous peeling round may give several rows the same rank.
Each such row must be able to meet even the obligations shared with a tie. -/
theorem realization_of_peeling (rank : P → ℕ) (all : ∀ e, e ∈ D)
    (live : ∀ p, (allowed p).Nonempty) (inc : ∀ e ∈ D, (rows e).Nonempty)
    (full : ∀ p, (remaining rows D rank p).card ≤
      capacity rows site allowed (remaining rows D rank p) p) :
    Realizable rows site allowed := by
  classical
  have rowsel : ∀ p, ∃ U ∈ allowed p, ∀ e ∈ remaining rows D rank p, site e p ∈ U := by
    intro p
    let F := remaining rows D rank p
    obtain ⟨U,hU,eq⟩ := exists_mem_eq_sup (allowed p) (live p)
      (fun U => (hits rows site F p U).card)
    have b := full p
    unfold capacity at b
    rw [eq] at b
    have ht : hits rows site F p U = F :=
      eq_of_subset_of_card_le (filter_subset _ _) b
    exact ⟨U,hU,fun e he => (mem_filter.mp (show e ∈ hits rows site F p U from ht.symm ▸ he)).2.2⟩
  choose f hf cover using rowsel
  refine ⟨f,hf,?_⟩
  intro e
  obtain ⟨p,hp,low⟩ := exists_min_image (rows e) rank (inc e (all e))
  exact ⟨p,hp,cover p e (mem_filter.mpr ⟨mem_filter.mpr ⟨all e,hp⟩,low⟩)⟩

end Erdos287.Scheme16Component
