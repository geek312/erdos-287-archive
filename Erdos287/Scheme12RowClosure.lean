import Mathlib

/-! A finite selection lemma for disjoint rows of sites. A retained row
keeps its original omissions. The final blanket of forbidden entries is
imposed only on the remaining rows, after the charging argument. -/
namespace Erdos287.Scheme12RowClosure
open Finset
open scoped Classical

def neighbours (S : Finset ℕ) : Finset ℕ :=
  S.image (· + 1) ∪ (S.filter (0 < ·)).image (· - 1)

theorem mem_neighbours {n : ℕ} {S : Finset ℕ} :
    n ∈ neighbours S ↔ ∃ k ∈ S, k+1 = n ∨ n+1 = k := by
  simp only [neighbours,mem_union,mem_image,mem_filter]
  constructor
  · rintro (⟨k,h,e⟩ | ⟨k,⟨h,hk⟩,e⟩)
    · exact ⟨k,h,.inl e⟩
    · exact ⟨k,h,.inr (by omega)⟩
  · rintro ⟨k,h,e|e⟩
    · exact .inl ⟨k,h,e⟩
    · exact .inr ⟨k,⟨h,by omega⟩,by omega⟩

theorem neighbours_mono : Monotone neighbours := by
  intro S T h n hn
  obtain ⟨k,hk,e⟩ := mem_neighbours.mp hn
  exact mem_neighbours.mpr ⟨k,h hk,e⟩

theorem neighbours_bound (S : Finset ℕ) : (neighbours S).card ≤ 2*S.card := by
  unfold neighbours
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le
    (card_image_le.trans (card_le_card (filter_subset _ _))))

/-- Every retained omission blocks at most two sites. The coefficient
16 is exactly 1000 − 3 · 328. Pins include any prescribed endpoints. -/
theorem closure_bound (B O E P U : Finset ℕ)
    (blocked : U ⊆ P ∪ neighbours (E ∪ O))
    (few : 1000*O.card ≤ 328*B.card) (many : 672*B.card ≤ 1000*U.card) :
    16*B.card ≤ 1000*P.card + 2000*E.card := by
  have h := (card_le_card blocked).trans (card_union_le _ _)
  have h' := neighbours_bound (E ∪ O)
  have h'' := card_union_le E O
  omega

theorem blanket_bound {B P Q : Finset ℕ}
    (free : 328*B.card ≤ 1000*(B \ P).card)
    (rare : 1000*(B ∩ Q).card ≤ 3*B.card) :
    325*B.card ≤ 1000*(B \ (P ∪ Q)).card := by
  have sub : B \ P ⊆ (B \ (P ∪ Q)) ∪ (B ∩ Q) := by
    intro n hn
    obtain ⟨hb,hp⟩ := mem_sdiff.mp hn
    by_cases hq : n ∈ Q
    · exact mem_union_right _ (mem_inter.mpr ⟨hb,hq⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,by simp [hp,hq]⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- With seed omissions E and original omissions F, block neighbours
only of the seed and the part of F retained on B. -/
def blockedBy (E P F B : Finset ℕ) := P ∪ neighbours (E ∪ (B ∩ F))

private theorem blocked_mono (E P F : Finset ℕ) : Monotone (blockedBy E P F) := by
  intro B C h
  exact union_subset_union (by rfl) (neighbours_mono
    (union_subset_union (by rfl) (inter_subset_inter h (by rfl))))

/-- Select rows of bounded total size. On every unselected row the
0.328 margin holds before applying Q and 0.325 survives afterwards.
The original omissions F need only be feasible against the seed,
their own neighbours and the pins. -/
theorem select_rows {ι : Type*} (I : Finset ι) (row : ι → Finset ℕ)
    (dis : (↑I : Set ι).PairwiseDisjoint row) (E P F Q : Finset ℕ)
    (feasible : Disjoint F (P ∪ neighbours (E ∪ F)))
    (rare : ∀ i ∈ I, 1000*(row i ∩ Q).card ≤ 3*(row i).card) :
    ∃ J ⊆ I, let B := J.biUnion row
             let C := blockedBy E P F B
             16*B.card ≤ 1000*P.card + 2000*E.card ∧
             ∀ i ∈ I, i ∉ J → 328*(row i).card ≤ 1000*(row i \ C).card ∧
               325*(row i).card ≤ 1000*(row i \ (C ∪ Q)).card := by
  let valid := fun J : Finset ι =>
    1000*(J.biUnion row \ blockedBy E P F (J.biUnion row)).card ≤ 328*(J.biUnion row).card
  have ex : (I.powerset.filter valid).Nonempty := ⟨∅,by simp [valid]⟩
  obtain ⟨J,hJ,maxJ⟩ := exists_max_image _ card ex
  obtain ⟨hsub,hvalid⟩ := mem_filter.mp hJ
  have ji := mem_powerset.mp hsub
  let B := J.biUnion row
  let C := blockedBy E P F B
  change 1000*(B \ C).card ≤ 328*B.card at hvalid
  refine ⟨J,ji,?_,?_⟩
  · have sub : B ∩ F ⊆ B \ C := by
      intro n hn
      obtain ⟨hB,hF⟩ := mem_inter.mp hn
      refine mem_sdiff.mpr ⟨hB,fun hc => disjoint_left.mp feasible hF ?_⟩
      exact (union_subset_union (Subset.refl P)
        (neighbours_mono (union_subset_union (Subset.refl E) inter_subset_right))) hc
    apply closure_bound B (B ∩ F) E P (B ∩ C) inter_subset_right
    · exact (Nat.mul_le_mul_left 1000 (card_le_card sub)).trans hvalid
    · have h := card_sdiff_add_card_inter B C
      omega
  · intro i hi hn
    suffices free : 328*(row i).card ≤ 1000*(row i \ C).card from
      ⟨free,blanket_bound free (rare i hi)⟩
    by_contra! bad
    have sep : Disjoint (row i) B := by
      refine disjoint_left.mpr fun n h₁ h₂ => ?_
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp h₂
      exact disjoint_left.mp (dis hi (ji hj) (fun e => hn (e ▸ hj))) h₁ h
    have val : valid (insert i J) := by
      unfold valid
      rw [biUnion_insert]
      change 1000*((row i ∪ B) \ blockedBy E P F (row i ∪ B)).card ≤ 328*(row i ∪ B).card
      have sub : ((row i ∪ B) \ blockedBy E P F (row i ∪ B)) ⊆
          (row i \ C) ∪ (B \ C) := by
        intro n h
        obtain ⟨hu,hc⟩ := mem_sdiff.mp h
        have no : n ∉ C := fun a => hc (blocked_mono E P F (subset_union_right) a)
        exact mem_union.mpr ((mem_union.mp hu).imp
          (fun v => mem_sdiff.mpr ⟨v,no⟩) (fun v => mem_sdiff.mpr ⟨v,no⟩))
      have h := (card_le_card sub).trans (card_union_le _ _)
      rw [card_union_of_disjoint sep]
      omega
    have h := maxJ (insert i J) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hi ji),val⟩)
    rw [card_insert_of_notMem hn] at h
    omega

end Erdos287.Scheme12RowClosure
