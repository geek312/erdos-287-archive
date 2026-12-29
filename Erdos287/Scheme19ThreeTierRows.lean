import Erdos287.Scheme19RowPrices
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


open Scheme17Hyper

variable {M L : ℕ} {P D : Finset ℕ} {pins : ℕ → Finset ℕ}

def carryRows (L M : ℕ) (pins : ℕ → Finset ℕ) (p : ℕ) :=
  (prune (arithOptions L M) pins p).filter (fun U => CarryCompatible p U (cofactorSet U p))

theorem carry_rows_actual (band : Critical P M) (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty)
    (forces : ∀ p ∈ P, pins p ⊆ cofactorSet D p) :
    ∀ p ∈ P, cofactorSet D p ∈ carryRows L M pins p := by
  intro p h
  have inside : ∀ n ∈ D, 0 < n ∧ n ≤ M := fun n hn =>
    ⟨lt_of_lt_of_le (by decide) (ok.two_le n hn),(D.le_max' _ hn).trans_eq hm⟩
  obtain ⟨hp,u⟩ := band p h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨arith_selected ok hm hl hp,forces p h⟩,?_⟩
  rw [←secondLayer_eq hp.pos]
  refine ⟨?_,two_layer_carry hp inside u (by simpa [Scheme14.mass] using ok.sum_inv_eq_one)⟩
  intro k
  rw [secondLayer_eq hp.pos,mem_cofactorSet hp.pos]

theorem carry_actual_links (band : Critical P M) (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) :
    ∀ p ∈ P, ∀ q ∈ P, linkView p q (cofactorSet D p) = linkView q p (cofactorSet D q) := by
  have hl : 0 < D.min' ok.nonempty := lt_of_lt_of_le (by decide)
    (ok.two_le _ (D.min'_mem ok.nonempty))
  exact (tier_gluing_iff (L:=0) band (cofactorSet D)
    (fun p h => (arith_mem.mp (arith_selected ok hm hl (band p h).1)).1)).mpr
    ⟨D,fun p h k => by rw [mem_cofactorSet (band p h).1.pos,mul_comm]⟩

variable {E : Type*} {rows : E → Finset ℕ} {site : E → ℕ → ℕ} {F : Finset E}

def tierStep (P : Finset ℕ) (F : Finset E) (rows : E → Finset ℕ)
    (site : E → ℕ → ℕ) (a : ℕ → Finset (Finset ℕ)) (p : ℕ) :=
  (a p).filter fun U =>
    (∀ q ∈ P, ∃ V ∈ a q, linkView p q U = linkView q p V) ∧
    ∀ e ∈ F, ∃ q ∈ P, q ∈ rows e ∧ ∃ V ∈ a q,
      site e q ∈ V ∧ (q = p → U = V) ∧ linkView p q U = linkView q p V

def tierRows (P : Finset ℕ) (F : Finset E) (rows : E → Finset ℕ)
    (site : E → ℕ → ℕ) (L M : ℕ) (pins : ℕ → Finset ℕ) (r : ℕ) :=
  (tierStep P F rows site)^[r] (carryRows L M pins)

theorem tier_step_mono : Monotone (tierStep P F rows site) := by
  intro a b le p U hu
  obtain ⟨x,y,z⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨le p x,?_,?_⟩
  · intro q hq
    obtain ⟨V,v,f⟩ := y q hq
    exact ⟨V,le q v,f⟩
  intro e he
  obtain ⟨q,hq,t,V,v,f⟩ := z e he
  exact ⟨q,hq,t,V,le q v,f⟩

theorem tier_rows_sub (P : Finset ℕ) (F : Finset E) (rows : E → Finset ℕ)
    (site : E → ℕ → ℕ) (L M : ℕ) (pins : ℕ → Finset ℕ) (r : ℕ) :
    tierRows P F rows site L M pins r ≤ prune (arithOptions L M) pins := by
  induction r with
  | zero => exact fun _ => filter_subset _ _
  | succ r ih =>
    rw [tierRows,Function.iterate_succ_apply']
    exact fun p => (filter_subset _ _).trans (ih p)

theorem tier_rows_actual (band : Critical P M) (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty)
    (forces : ∀ p ∈ P, pins p ⊆ cofactorSet D p)
    (inc : Covers D P rows site F) (r : ℕ) :
    ∀ p ∈ P, cofactorSet D p ∈ tierRows P F rows site L M pins r p := by
  have link := carry_actual_links band ok hm
  induction r with
  | zero => exact carry_rows_actual band ok hm hl forces
  | succ r ih =>
    rw [tierRows,Function.iterate_succ_apply']
    intro p h
    refine mem_filter.mpr ⟨ih p h,fun q hq => ⟨_,ih q hq,link p h q hq⟩,?_⟩
    intro e he
    obtain ⟨q,hq,t,g⟩ := inc e he
    exact ⟨q,hq,t,_,ih q hq,(mem_cofactorSet (band _ hq).1.pos).mpr g,
      fun eq => congrArg (cofactorSet D) eq.symm,link p h q hq⟩

end
end Erdos287.Scheme19Row
