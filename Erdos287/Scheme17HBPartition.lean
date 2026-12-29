import Erdos287.Scheme16BilinearNorms

namespace Erdos287.Scheme17HB
open Finset
noncomputable section
set_option maxHeartbeats 600000

abbrev Index := Fin 8
abbrev Box := Index → ℝ

def mass (x : Box) (s : Finset Index) := ∑ i ∈ s, x i

/-- An actual partition of indices. The third block may be the long side. -/
def Triple (x : Box) (w : ℝ) : Prop :=
  ∃ A B C : Finset Index,
    Disjoint A B ∧ Disjoint (A ∪ B) C ∧ A ∪ B ∪ C = univ ∧
    w ≤ mass x A ∧ w ≤ mass x B ∧ w ≤ mass x C ∧
    ((1/3 ≤ mass x A + mass x B ∧ mass x A + mass x B ≤ 1/2) ∨
      (1/3 ≤ mass x C ∧ mass x C ≤ 1/2))

theorem balanced_side (x : Box) (nn : ∀ i, 0 ≤ x i) (one : mass x univ = 1)
    (cap : ∀ i, x i ≤ 2/3) :
    ∃ A B : Finset Index, Disjoint A B ∧ A ∪ B = univ ∧
      1/3 ≤ mass x A ∧ 1/3 ≤ mass x B := by
  classical
  let T := univ.powerset.filter fun A => 1/3 ≤ mass x A
  obtain ⟨A,hA,minA⟩ := exists_min_image T Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr (by simp), by rw [one];norm_num⟩⟩
  have low := (mem_filter.mp hA).2
  have ne : A.Nonempty := nonempty_iff_ne_empty.mpr (by
    intro eq; rw [eq] at low; norm_num [mass] at low)
  have cut : ∀ i ∈ A, mass x (A.erase i) < 1/3 := by
    intro i hi
    by_contra! g
    exact (card_erase_lt_of_mem hi).not_ge
      (minA _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),g⟩))
  have upper : mass x A ≤ 2/3 := by
    obtain ⟨i,hi⟩ := ne
    by_cases c : A.erase i = ∅
    · have id := sum_erase_add A x hi
      rw [c,sum_empty,zero_add] at id
      unfold mass; rw [← id]; exact cap i
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr c
    obtain ⟨ji,ja⟩ := mem_erase.mp hj
    have h : x i + x j ≤ mass x A := by
      have sub : ({i,j} : Finset Index) ⊆ A := by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl <;> assumption
      have v := sum_le_sum_of_subset_of_nonneg (f:=x) sub (fun k _ _ => nn k)
      simpa [mass,ji.symm] using v
    have a := cut i hi
    have b := cut j ja
    unfold mass at *
    rw [sum_erase_eq_sub hi] at a
    rw [sum_erase_eq_sub ja] at b
    linarith
  refine ⟨A,univ \ A,disjoint_sdiff_self_right, by simp,low,?_⟩
  have id := sum_sdiff (f := x) (subset_univ A)
  unfold mass at *
  linarith

theorem split_large_side (x : Box) (w : ℝ) {A B : Finset Index} {i : Index}
    (d : Disjoint A B) (un : A ∪ B = univ)
    (la : 1/3 ≤ mass x A) (lb : 1/3 ≤ mass x B)
    (one : mass x univ = 1) (hw : w ≤ 1/24) (hi : i ∈ A)
    (mx : ∀ j ∈ A, x j ≤ x i) (slack : w ≤ mass x A - x i) : Triple x w := by
  have eq : mass x (A.erase i) = mass x A - x i := sum_erase_eq_sub hi
  have pair : A.erase i ∪ {i} = A := by ext j; simp; grind
  have val : mass x {i} = x i := by simp [mass]
  have g : w ≤ x i := by
    by_contra! h
    have size : (A.card:ℝ) ≤ 8 := by exact_mod_cast (show A.card ≤ 8 by simpa using card_le_univ A)
    have pos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    have strict := sum_le_card_nsmul A x (x i) mx
    rw [nsmul_eq_mul] at strict
    unfold mass at la
    nlinarith
  have sum : mass x A + mass x B = 1 := by unfold mass; rw [← sum_union d,un]; exact one
  refine ⟨A.erase i,{i},B,by simp,by rwa [pair],by rwa [pair],by linarith,by linarith,
    by linarith,?_⟩
  rcases le_total (mass x A) (1/2) with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem three_blocks (x : Box) (nn : ∀ i, 0 ≤ x i) (one : mass x univ = 1)
    (cap : ∀ i, x i ≤ 2/3) (w : ℝ) (hw : w ≤ 1/24)
    (pair : ∀ i j, i ≠ j → x i + x j ≤ 1-2*w) : Triple x w := by
  obtain ⟨A,B,d,un,la,lb⟩ := balanced_side x nn one cap
  have ne : ∀ S, 1/3 ≤ mass x S → S.Nonempty := by
    intro S h
    apply nonempty_iff_ne_empty.mpr
    intro e; rw [e] at h; norm_num [mass] at h
  obtain ⟨i,hi,mi⟩ := exists_max_image A x (ne A la)
  obtain ⟨j,hj,mj⟩ := exists_max_image B x (ne B lb)
  have lt : i ≠ j := fun e => disjoint_left.mp d hi (e.symm ▸ hj)
  by_cases h : w ≤ mass x A - x i
  · exact split_large_side x w d un la lb one hw hi mi h
  have id : mass x A + mass x B = 1 := by unfold mass; rw [← sum_union d,un]; exact one
  exact split_large_side x w d.symm (by rwa [union_comm]) lb la one hw hj mj
    (by linarith [pair i j lt])

end
end Erdos287.Scheme17HB
