import Erdos287.Scheme19CartesianBoxes
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {X J i j : ℕ} {v b : Tuple}

def rim (X J n : ℕ) := (n:ℝ) ≤ (X:ℝ)/J * ratio J^8 ∨ (X:ℝ) ≤ n * ratio J^16

theorem on_boundary (jp : 1 ≤ meshCut X j) (hv : v ∈ live X i)
    (hk : Scheme18Witness.key (meshCut X j) v = b) (hb : ¬core X (meshCut X j) b) :
    rim X (meshCut X j) (i+1) := by
  obtain ⟨l,u⟩ := corner_bounds jp (factor_pos hv) hk
  rw [fact_product (mem_filter.mp hv).1] at l u
  have rp := zero_lt_one.trans (ratio_pos jp)
  rcases not_and_or.mp hb with h|h
  · exact Or.inl (u.le.trans (mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity)))
  · exact Or.inr ((le_of_not_gt h).trans (mul_le_mul_of_nonneg_right l (by positivity)))

theorem rim_card (J X : ℕ) (pos : 1 ≤ J) (s : Finset ℕ)
    (hi : ∀ n ∈ s, n ≤ X) (lo : ∀ n ∈ s, rim X J n) :
    s.card ≤ 65793*(X/J+1) := by
  have hp : 1 ≤ (J:ℝ) := by exact_mod_cast pos
  have u : 0 ≤ 1/(J:ℝ) := by positivity
  have v : 1/(J:ℝ) ≤ 1 := by rw [div_le_one (by positivity)];exact hp
  have expand : ∀ k : ℕ, (1+1/(J:ℝ))^k ≤ 1+((2:ℝ)^k-1)*(1/J) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ,pow_succ]
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      have g : 0 ≤ ((2:ℝ)^k-1)*(1/(J:ℝ))*(1-1/J) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) u) (by linarith)
      linarith
  have sub : s ⊆ Icc 0 (256*(X/J+1)) ∪ Icc (X-65535*(X/J+1)) X := by
    intro n hn
    rcases lo n hn with b|b
    · have hr : ratio J ≤ 2 := by unfold ratio;linarith
      have rp : 0 < ratio J := zero_lt_one.trans (ratio_pos pos)
      have bound : (X:ℝ)/J ≤ ((X/J:ℕ):ℝ)+1 := by
        rw [div_le_iff₀ (by positivity),add_mul,one_mul]
        exact_mod_cast (Nat.lt_div_mul_add pos).le
      have e := b.trans (mul_le_mul bound (pow_le_pow_left₀ rp.le hr 8) (by positivity) (by positivity))
      have a : n ≤ 256*(X/J+1) := by
        exact_mod_cast (show (n:ℝ) ≤ 256*(((X/J:ℕ):ℝ)+1) by linarith)
      exact mem_union_left _ (mem_Icc.mpr ⟨by omega,a⟩)
    have le : (n:ℝ) ≤ X := by exact_mod_cast hi n hn
    have up : (X:ℝ) ≤ (n:ℝ)+65535*((X:ℝ)/J) := by
      have h := b.trans (mul_le_mul_of_nonneg_left (expand 16) (Nat.cast_nonneg _))
      rw [div_eq_mul_one_div (X:ℝ) (J:ℝ)]
      linarith [mul_le_mul_of_nonneg_right le u]
    have bound : (X:ℝ)/J ≤ ((X/J:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ (by positivity),add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add pos).le
    have zz : X ≤ n+65535*(X/J+1) := by
      exact_mod_cast (show (X:ℝ) ≤ (n:ℝ)+65535*(((X/J:ℕ):ℝ)+1) by linarith)
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,hi n hn⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc,Nat.card_Icc,Nat.sub_zero]
  have boost (x a : ℕ) : x+1-(x-a) ≤ a+1 := by omega
  exact (Nat.add_le_add_left (boost X _) _).trans (by linarith only [Nat.zero_le (X/J)])


def stripSites (X j : ℕ) :=
  (range X).filter (fun i => i+1 ∈ smallPowers (roughCut X) X.log2 ∨ rim X (meshCut X j) (i+1))

theorem strip_card (jp : 1 ≤ meshCut X j) :
    (stripSites X j).card ≤ 300*(roughCut X*X.log2 + 256*(X / meshCut X j)+257) := by
  let s := (Icc 1 X).filter (rim X (meshCut X j))
  have b := rim_card _ X jp s (fun n h => (mem_Icc.mp (mem_filter.mp h).1).2)
    (fun n h => (mem_filter.mp h).2)
  have v : (smallPowers (roughCut X) X.log2).card ≤ roughCut X*X.log2 := by
    apply card_image_le.trans
    rw [card_product]
    simpa using Nat.mul_le_mul_right (Icc 1 X.log2).card
      (card_filter_le (s:=Icc 1 (roughCut X)) Nat.Prime)
  have sub : (stripSites X j).card ≤ (smallPowers (roughCut X) X.log2 ∪ s).card := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i h
      obtain ⟨hi,l⟩ := mem_filter.mp h
      exact mem_union.mpr (l.imp_right fun z => mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.succ_pos i,mem_range.mp hi⟩,z⟩)
    · exact (add_left_injective 1).injOn
  have := sub.trans ((card_union_le _ _).trans (Nat.add_le_add v b))
  exact this.trans (by linarith only [Nat.zero_le (roughCut X*X.log2),Nat.zero_le (X/meshCut X j)])

theorem edge_contains_cut (jp : 1 ≤ meshCut X j) (h : i ∈ cutSites X (roughCut X) (meshCut X j)) :
    i ∈ stripSites X j := by
  obtain ⟨hr,hh⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hr,?_⟩
  have rp := ratio_pos jp
  rcases hh with h|h|h
  · exact Or.inl h
  · right;left
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ rp.le))
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le jp).mp h
  · exact Or.inr (Or.inr (h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ rp.le (by decide : 8 ≤ 16)) (by positivity))))

end
end Erdos287.Scheme19Rect