import Erdos287.Scheme17HypergraphAndCoupling

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]
    {rows : E → Finset P} {site : E → P → S}
    {a b : P → Finset (Finset S)} {p q : P} {s : S} {H : Finset S}

def Ban (a : P → Finset (Finset S)) (p : P) (H : Finset S) : Prop :=
  ∀ U ∈ a p, ¬ H ⊆ U

/-- A forbidden set of any arity has only one unresolved entry. -/
def UnitBan (a : P → Finset (Finset S)) (p : P) (s : S) : Prop :=
  ∃ H, Ban a p H ∧ s ∈ H ∧ ∀ U ∈ a p, H.erase s ⊆ U

omit [DecidableEq P] in
theorem unit_ban_iff : UnitBan a p s ↔ ∀ U ∈ a p, s ∉ U := by
  constructor
  · rintro ⟨H,h,_,pins⟩ U u x
    apply h U u
    intro z hz
    by_cases k : z = s
    · exact k.symm ▸ x
    exact pins U u (mem_erase.mpr ⟨k,hz⟩)
  intro no
  exact ⟨{s},fun U h k => no U h (k (mem_singleton_self _)),mem_singleton_self _,
    fun _ _ => by simp⟩

def Must (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) (q : P) (y : S) : Prop :=
  ∃ e, q ∈ rows e ∧ y = site e q ∧
    ∀ p ∈ rows e, p ≠ q → UnitBan a p (site e p)

def hyperReduce (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) (p : P) : Finset (Finset S) :=
  (a p).filter fun U => ∀ y, Must rows site a p y → y ∈ U

theorem hyper_unit_propagation {e : E} (pair : rows e = {p,q})
    (bad : Ban a p H) (target : site e p ∈ H)
    (pins : ∀ U ∈ a p, H.erase (site e p) ⊆ U) :
    (∀ U ∈ a p, site e p ∉ U) ∧ Must rows site a q (site e q) ∧
      ∀ V ∈ hyperReduce rows site a q, site e q ∈ V := by
  have b : UnitBan a p (site e p) := ⟨H,bad,target,pins⟩
  have m : Must rows site a q (site e q) := by
    refine ⟨e,by simp [pair],rfl,?_⟩
    intro r hr ne
    rw [pair,mem_insert,mem_singleton] at hr
    exact (hr.resolve_right ne).symm ▸ b
  exact ⟨unit_ban_iff.mp b,m,fun V h => (mem_filter.mp h).2 _ m⟩

theorem must_sound {f : P → Finset S} (ok : ∀ p, f p ∈ a p)
    (hits : ∀ e, ∃ p ∈ rows e, site e p ∈ f p)
    (h : Must rows site a p s) : s ∈ f p := by
  obtain ⟨e,_,rfl,no⟩ := h
  obtain ⟨r,hr,k⟩ := hits e
  by_cases eq : r = p
  · subst r;exact k
  exact (unit_ban_iff.mp (no r hr eq) _ (ok r) k).elim

omit [DecidableEq P] in
theorem hyper_reduce_subset (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) : hyperReduce rows site a ≤ a :=
  fun _ => filter_subset _ _

omit [DecidableEq P] in
theorem hyper_reduce_mono (rows : E → Finset P) (site : E → P → S) :
    Monotone (hyperReduce rows site) := by
  intro x y le p U hu
  obtain ⟨h,f⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨le p h,fun s m => f s ?_⟩
  obtain ⟨e,ep,eq,k⟩ := m
  exact ⟨e,ep,eq,fun r hr ne => unit_ban_iff.mpr fun V hv =>
    unit_ban_iff.mp (k r hr ne) V (le r hv)⟩

theorem hyper_reduce_iff :
    Realizable rows site (hyperReduce rows site a) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f,s,h⟩
    exact ⟨f,fun p => (mem_filter.mp (s p)).1,h⟩
  rintro ⟨f,s,h⟩
  exact ⟨f,fun p => mem_filter.mpr ⟨s p,fun _ m => must_sound s h m⟩,h⟩

theorem hyper_iterate_iff (n : ℕ) :
    Realizable rows site ((hyperReduce rows site)^[n] a) ↔ Realizable rows site a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hyper_reduce_iff,ih]

/-- Every strict round deletes at least one pattern. -/
theorem hyper_fixed_point [Fintype P]
    (rows : E → Finset P) (site : E → P → S) (a : P → Finset (Finset S)) :
    ∃ n ≤ ∑ p, (a p).card, let b := (hyperReduce rows site)^[n] a;
                            hyperReduce rows site b = b ∧
                            (Realizable rows site b ↔ Realizable rows site a) := by
  suffices more : ∀ N : ℕ, ∀ c : P → Finset (Finset S), (∑ p, (c p).card) ≤ N →
      ∃ n ≤ N, hyperReduce rows site ((hyperReduce rows site)^[n] c) =
       (hyperReduce rows site)^[n] c by
    obtain ⟨n,k,h⟩ := more _ a le_rfl
    exact ⟨n,k,h,hyper_iterate_iff n⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c z
    let b := hyperReduce rows site c
    by_cases eq : b = c
    · exact ⟨0,Nat.zero_le _,eq⟩
    have dec : (∑ p, (b p).card) < ∑ p, (c p).card := by
      have ub : b ≤ c := hyper_reduce_subset rows site c
      obtain ⟨p,hp⟩ := Function.ne_iff.mp eq
      exact sum_lt_sum (fun i _ => card_le_card (ub i)) ⟨p,mem_univ _,
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ub _,hp⟩)⟩
    obtain ⟨n,h,k⟩ := ih _ (dec.trans_le z) b le_rfl
    exact ⟨n+1,by omega,by rw [Function.iterate_succ_apply];exact k⟩

end
end Erdos287.Scheme18Global

