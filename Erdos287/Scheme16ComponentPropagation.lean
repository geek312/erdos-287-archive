import Erdos287.Scheme16ComponentCapacity

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin
noncomputable section
set_option maxHeartbeats 1000000

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]

open scoped Classical

def forced (rows : E → Finset P) (site : E → P → S)
    (D : Finset E) (a : P → Finset (Finset S)) (p : P) :=
  (D.filter fun e => p ∈ rows e ∧
    ∀ q ∈ rows e, q ≠ p → ∀ U ∈ a q, site e q ∉ U).image (fun e => site e p)

def step (rows : E → Finset P) (site : E → P → S) (D : Finset E)
    (a : P → Finset (Finset S)) := prune a (forced rows site D a)

def propagate (rows : E → Finset P) (site : E → P → S)
    (D : Finset E) (a : P → Finset (Finset S)) (n : ℕ) :=
  (step rows site D)^[n] a

variable {rows : E → Finset P} {site : E → P → S}
    {options allowed : P → Finset (Finset S)} {pins : P → Finset S} {D : Finset E} {p : P}

theorem step_sub (a : P → Finset (Finset S)) :
    step rows site D a p ⊆ a p := filter_subset _ _

theorem step_iff :
    Realizable rows site (step rows site D allowed) ↔ Realizable rows site allowed := by
  constructor
  · rintro ⟨f,h,c⟩
    exact ⟨f,fun p => step_sub allowed (h p),c⟩
  rintro ⟨f,h,c⟩
  refine ⟨f,fun p => mem_filter.mpr ⟨h p,?_⟩,c⟩
  intro j hj
  obtain ⟨e,he,rfl⟩ := mem_image.mp hj
  obtain ⟨q,hq,t⟩ := c e
  by_cases v : q=p
  · subst q;exact t
  exact ((mem_filter.mp he).2.2 q hq v _ (h q) t).elim

theorem propagation_iff (n : ℕ) :
    Realizable rows site (propagate rows site D allowed n) ↔ Realizable rows site allowed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold propagate at *
    rw [Function.iterate_succ_apply',step_iff,ih]

/-- A stationary family is reached after at most the initial number
of choices. An empty row or a capacity deficit can be read at any step. -/
theorem stable [Fintype P] (a : P → Finset (Finset S)) (k : ℕ)
    (h : ∑ p, (a p).card ≤ k) :
    step rows site D (propagate rows site D a k) = propagate rows site D a k := by
  let F := step rows site D
  induction k generalizing a with
  | zero =>
    change F a = a
    funext p
    have t := single_le_sum (f:=fun q => (a q).card) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero (t.trans h))
    exact Subset.antisymm (step_sub _) (e.symm ▸ empty_subset _)
  | succ k ih =>
    by_cases stop : F a = a
    · have fix : F^[k+1] a = a := Function.iterate_fixed stop _
      change F (F^[k+1] a) = F^[k+1] a
      rw [fix,stop]
    have low : ∑ p, (F a p).card < ∑ p, (a p).card := by
      obtain ⟨p,t⟩ := Function.ne_iff.mp stop
      refine sum_lt_sum (fun _ _ => card_le_card (step_sub _))
        ⟨p,mem_univ _,lt_of_not_ge (fun bad => t (eq_of_subset_of_card_le (step_sub _) bad))⟩
    unfold propagate
    rw [Function.iterate_succ_apply]
    exact ih (F a) (Nat.le_of_lt_succ (low.trans_le h))

end
end Erdos287.Scheme16Component
