import Erdos287.Scheme15RowBoxDefs

/-! A coordinate replacement is the first half of an involution on two
copies of a product. Counting in these five copies gives a common anchor
without choosing it separately for the different prime powers. -/
namespace Erdos287.Scheme15Pool
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def box (A B : Finset ℕ) : Finset Quad := A ×ˢ (B ×ˢ (B ×ˢ B))

def step (i : Fin 5) (x y : Quad) : Quad :=
  (if 1 ≤ i.val then y.1 else x.1, if 2 ≤ i.val then y.2.1 else x.2.1,
    if 3 ≤ i.val then y.2.2.1 else x.2.2.1, if 4 ≤ i.val then y.2.2.2 else x.2.2.2)

theorem undo (i : Fin 5) (x y : Quad) : step i (step i x y) (step i y x) = x := by
  unfold step
  split_ifs <;> rfl

theorem step_mem {A B : Finset ℕ} (i : Fin 5) {x y : Quad} (hx : x ∈ box A B)
    (hy : y ∈ box A B) : step i x y ∈ box A B := by
  simp only [box,mem_product] at hx hy ⊢
  unfold step
  split_ifs <;> simp only <;> tauto

def rejects (A B : Finset ℕ) (ok : Quad → Prop) :=
  (box A B).filter fun x => ¬ ok x

def path (ok : Quad → Prop) (x y : Quad) := ∀ i : Fin 5, ok (step i x y)

variable {A B : Finset ℕ} {ok : Quad → Prop}

private theorem stage_count (i : Fin 5) (ok : Quad → Prop) (A B : Finset ℕ) :
    (∑ x ∈ box A B, ∑ y ∈ box A B, if ¬ ok (step i x y) then 1 else 0) ≤
      (box A B).card * (rejects A B ok).card := by
  let S := box A B
  let T := (S ×ˢ S).filter fun z => ¬ok (step i z.1 z.2)
  have inj : T.card ≤ (rejects A B ok ×ˢ S).card := by
    refine card_le_card_of_injOn (fun z => (step i z.1 z.2,step i z.2 z.1)) ?_ ?_
    · intro z hz
      obtain ⟨mem,bad⟩ := mem_filter.mp hz
      obtain ⟨x,y⟩ := mem_product.mp mem
      exact mem_product.mpr ⟨mem_filter.mpr ⟨step_mem i x y,bad⟩,step_mem i y x⟩
    · intro x _ y _ e
      obtain ⟨a,b⟩ := Prod.mk.inj e
      exact Prod.ext ((undo i _ _).symm.trans (by rw [a,b,undo]))
        ((undo i _ _).symm.trans (by rw [b,a,undo]))
  rw [card_product,Nat.mul_comm] at inj
  unfold T at inj
  rw [card_filter,sum_product] at inj
  exact inj

theorem anchor (ok : Quad → Prop) (ha : (box A B).Nonempty) :
    ∃ x ∈ box A B, (rejects A B (path ok x)).card ≤ 5 * (rejects A B ok).card := by
  let S := box A B
  have tot : (∑ x ∈ S, (rejects A B (path ok x)).card) ≤
      ∑ _x ∈ S, 5 * (rejects A B ok).card := by
    calc
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ i : Fin 5, if ¬ok (step i x y) then 1 else 0 := by
        apply sum_le_sum
        intro x _
        unfold rejects
        rw [card_filter]
        refine sum_le_sum fun y _ => ?_
        split
        · next h =>
            obtain ⟨i,hi⟩ := not_forall.mp h
            simpa only [if_pos hi] using
              (single_le_sum (f:=fun j : Fin 5 => if ¬ok (step j x y) then 1 else 0)
                (fun _ _ => Nat.zero_le _) (mem_univ i))
        · exact Nat.zero_le _
      _ = ∑ i : Fin 5, ∑ x ∈ S, ∑ y ∈ S, if ¬ok (step i x y) then 1 else 0 := by
        simp_rw [sum_comm (s:=S) (t:=(univ : Finset (Fin 5)))]
      _ ≤ ∑ _i : Fin 5, S.card * (rejects A B ok).card :=
        sum_le_sum fun i _ => stage_count i ok A B
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id]; ring
  by_contra! h
  exact (not_lt_of_ge tot) (sum_lt_sum_of_nonempty ha h)

end
end Erdos287.Scheme15Pool
