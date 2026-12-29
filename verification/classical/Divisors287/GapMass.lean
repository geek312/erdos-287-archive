import Divisors287.Defects

/-! Counting disjoint omitted pairs inside the consecutive gaps. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {r : ℕ} (s : Fin r → ℕ)

def widthAt (i : Fin (r-1)) : ℕ := s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩

def gapPacking := ∑ i : Fin (r-1), (widthAt s i - 1) / 2

def bigGaps := univ.filter (fun i => 3 ≤ widthAt s i)

def excess := ∑ i : Fin (r-1), (widthAt s i - 2)

theorem packing_excess : gapPacking s ≤ excess s := by
  unfold gapPacking excess
  exact sum_le_sum fun i _ => by omega

theorem packing_bound :
    gapPacking s ≤ (bigGaps s).card * ((max_gap r s - 1) / 2) := by
  have h : gapPacking s = ∑ i ∈ bigGaps s, (widthAt s i - 1) / 2 := by
    unfold gapPacking bigGaps
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega
  rw [h]
  calc
    _ ≤ ∑ _ ∈ bigGaps s, (max_gap r s - 1) / 2 := by
      refine sum_le_sum fun i _ => ?_
      have hi : widthAt s i ≤ max_gap r s := le_sup (f:=widthAt s) (mem_univ i)
      omega
    _ = _ := by simp

theorem pack_interval {D M b : ℕ} {Z : Finset ℕ} (H : family D M b Z) (a d : ℕ) :
    (Z.filter (fun z => a < z ∧ z+1 < d)).card ≤ (d-a-1)/2 := by
  rw [← card_range ((d-a-1)/2)]
  refine card_le_card_of_injOn (fun z => (z-a-1)/2) ?_ ?_
  · intro z hz
    have := (mem_filter.mp hz).2
    apply mem_range.mpr
    change (z-a-1)/2 < (d-a-1)/2
    omega
  · intro x hx y hy e
    obtain ⟨hu,hx⟩ := mem_filter.mp hx
    obtain ⟨hv,hy⟩ := mem_filter.mp hy
    change (x-a-1)/2 = (y-a-1)/2 at e
    rcases lt_trichotomy x y with h|h|h
    · have := H.disjoint hu hv h
      omega
    · exact h
    · have := H.disjoint hv hu h
      omega

theorem packing (hr : 2 ≤ r) (hs : StrictMono s)
    (hf : 1 < s ⟨0,by omega⟩) (ht : ∑ i, 1/(s i:ℝ) = 1)
    {D M b : ℕ} {Z : Finset ℕ} (H : family D M b Z)
    (he : M = s ⟨r-1,by omega⟩) (hm : 100000 ≤ M) :
    Z.card ≤ gapPacking s := by
  have hu := first_denominator_le_div_exp_add_one hr hs hf ht
  rw [← he] at hu
  have hS : ∀ n ∈ denominators s, 0 < n ∧ n ≤ M := by
    intro n hn
    have h := denominators_bounds (by omega : 0 < r) hs hn
    exact ⟨lt_trans one_pos (hf.trans_le h.1), h.2.trans he.ge⟩
  have hden : mass (denominators s) = 1 := sum_denominators_reciprocals_eq_one hs ht
  have hp : large D M (denominators s) = ∅ := by simp [large,hden]
  have sub : Z ⊆ missed M (denominators s) := by
    have h := charged H hS
    rw [hp,card_empty,mul_zero,add_zero] at h
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁:=Z)
      (s₂:=missed M (denominators s))) h
    exact eq ▸ inter_subset_right
  let T (i : Fin (r-1)) := Z.filter (fun z =>
    s ⟨i.val,by omega⟩ < z ∧ z+1 < s ⟨i.val+1,by omega⟩)
  have all : Z ⊆ univ.biUnion T := by
    intro z hz
    obtain ⟨a,hz',u,v⟩ := mem_filter.mp (sub hz)
    have lo : s ⟨0,by omega⟩ ≤ z :=
      by exact_mod_cast hu.trans ((harmonic_margin hm).trans hz').le
    obtain ⟨i,left,right⟩ := exists_consecutive_crossing hr s lo ((mem_range.mp a).trans_eq he)
    have ne₁ : s ⟨i.val, by omega⟩ ≠ z := fun e => u (mem_denominators.mpr ⟨⟨i.val,by omega⟩,e⟩)
    have ne₂ : s ⟨i.val+1, by omega⟩ ≠ z+1 := fun e => v (mem_denominators.mpr ⟨⟨i.val+1,by omega⟩,e⟩)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨hz,lt_of_le_of_ne left ne₁,by omega⟩⟩
  exact (card_le_card all).trans (card_biUnion_le.trans
    (sum_le_sum fun i _ => pack_interval H (s ⟨i.val,by omega⟩) (s ⟨i.val+1,by omega⟩)))

end
end Erdos287.Denominator
