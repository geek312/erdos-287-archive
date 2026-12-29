import Erdos287.Scheme16ComponentCapacity

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin
noncomputable section
set_option maxHeartbeats 1000000

variable {E P S : Type*} [DecidableEq E] [DecidableEq P] [DecidableEq S]

/-- Each edge asks for weight w(e). A clique can collect
the same payment from at most one of the covered edges. -/
def Fractional (rows : E → Finset P) (site : E → P → S)
    (allowed : P → Finset (Finset S)) (D : Finset E) (p : P)
    (w : E → ℚ) (blocks : Finset (Finset E)) (price : Finset E → ℚ) : Prop :=
  (∀ B ∈ blocks, Clique site allowed p B ∧ 0 ≤ price B) ∧
  (∀ e ∈ vertices rows D p, w e ≤ ∑ B ∈ blocks, if e ∈ B then price B else 0)

variable {rows : E → Finset P} {site : E → P → S}
    {options allowed : P → Finset (Finset S)} {pins : P → Finset S} {D : Finset E} {p : P}

variable {w : E → ℚ} {blocks : Finset (Finset E)} {price : Finset E → ℚ}

omit [DecidableEq S] in
theorem paid {I : Finset E} (sub : I ⊆ vertices rows D p)
    (ind : Independent site allowed p I)
    (cover : Fractional rows site allowed D p w blocks price) :
    ∑ e ∈ I, w e ≤ ∑ B ∈ blocks, price B := by
  refine (sum_le_sum fun e he => cover.2 e (sub he)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun B hb => ?_
  obtain ⟨cl,hp⟩ := cover.1 B hb
  have h : (I.filter (· ∈ B)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,ib⟩ := mem_filter.mp hi
    obtain ⟨ji,jb⟩ := mem_filter.mp hj
    by_contra ne
    exact ind _ ii _ ji (cl i ib j jb ne)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left hp (by exact_mod_cast h)

omit [DecidableEq S] in
theorem fractional_alpha (cover : Fractional rows site allowed D p (fun _ => 1) blocks price) :
    (alpha rows site allowed D p:ℚ) ≤ ∑ B ∈ blocks, price B := by
  classical
  let T := (vertices rows D p).powerset.filter (Independent site allowed p)
  have h : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [Independent]⟩⟩
  obtain ⟨I,hi,eq⟩ := exists_mem_eq_sup T h Finset.card
  obtain ⟨u,j⟩ := mem_filter.mp hi
  change ((T.sup Finset.card : ℕ):ℚ) ≤ _
  rw [eq]
  simpa using paid (mem_powerset.mp u) j cover

theorem weighted_clique_obstruction (nonneg : ∀ e ∈ D, 0 ≤ w e)
    (bs : P → Finset (Finset E)) (cost : P → Finset E → ℚ)
    (covers : ∀ p ∈ D.biUnion rows, Fractional rows site allowed D p w (bs p) (cost p))
    (deficit : (∑ p ∈ D.biUnion rows, ∑ B ∈ bs p, cost p B) < ∑ e ∈ D, w e) :
    ¬ Realizable rows site allowed := by
  rintro ⟨f,ok,all⟩
  apply deficit.not_ge
  calc
    _ ≤ ∑ e ∈ D, ∑ p ∈ D.biUnion rows,
          if p ∈ rows e ∧ site e p ∈ f p then w e else 0 := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨p,r,g⟩ := all e
      have t := single_le_sum (f := fun q => if q ∈ rows e ∧ site e q ∈ f q then w e else 0)
        (fun q _ => by split <;> simp [nonneg e he])
        (mem_biUnion.mpr ⟨e,he,r⟩ : p ∈ D.biUnion rows)
      simpa only [if_pos (And.intro r g)] using t
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter]
      exact paid (I:=hits rows site D p (f p))
        (fun e h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
        (hits_independent (ok p)) (covers p hp)

end
end Erdos287.Scheme16Component
