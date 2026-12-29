import Erdos287GapTheory.ConstellationIntervals
import Erdos287GapTheory.MaynardBridge

namespace Erdos287GapTheory.Constellation
open Finset

abbrev fixedSet := D (fun _ => 100) 399
abbrev fixedW := treeW 399 (fun _ => 100)
theorem fixed_size : fixedSet.card=400 := card_D (fun _ => le_rfl) 399

theorem pairAt_of_sieve {S : Finset ℕ} {W N : ℕ} (w : ℕ → ℝ)
    (hw : ∀ n ∈ AffineSieve.window N, 0 ≤ w n)
    (h : AffineSieve.S₁ N w < AffineSieve.S₂ N (fun i : S => W/i.val) w) :
    pairAt S W N := by
  obtain ⟨n,hn,hcount⟩ := AffineSieve.extract_pair hw h
  obtain ⟨i,j,hij,hi,hj⟩ := AffineSieve.paired_indices hcount
  have hwin := mem_Icc.mp hn
  have h8 : 5*n≤8*N := by omega
  have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact ⟨n,i,j,hwin.1,h8,i.property,j.property,hl,hi,hj⟩
  · exact ⟨n,j,i,hwin.1,h8,j.property,i.property,hg,hj,hi⟩

theorem canonical_bounded_gap_of_sieve (k : ℕ) (q : ℕ → ℕ) (hq : ∀ m, 100 ≤ q m)
    (S : Finset ℕ) (hS : S = D q k) (W : ℕ) (hW : 0 < W) (hd : lcmSet S ∣ W) {N₀ : ℕ}
    (h : ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ AffineSieve.window N, 0 ≤ w n) ∧
      AffineSieve.S₁ N w < AffineSieve.S₂ N (fun i : S => W/i.val) w) :
    ∀ X ≥ max N₀ (largeN W), ∃ Y : ℝ,
      (X:ℝ) ≤ Y ∧ (8/5:ℝ)*Y ≤ (3*W:ℕ)*X ∧
      ∀ M : ℕ, Y≤M → (M:ℝ)≤(8/5:ℝ)*Y → M ∉ ExceptionalMaxima := by
  subst S
  intro X hx
  obtain ⟨w,hw,hs⟩ := h X ((le_max_left _ _).trans hx)
  exact bounded_gap_of_hits hq hW hd ((le_max_right _ _).trans hx)
    (pairAt_of_sieve (S := D q k) (W := W) w hw hs)

/-- Keeping the statement parametrized avoids evaluating the enormous closed
tree while checking the fixed-size specialization. -/
def SieveGapStatement (S : Finset ℕ) (W N₀ : ℕ) : Prop :=
  (∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ AffineSieve.window N, 0 ≤ w n) ∧
      AffineSieve.S₁ N w < AffineSieve.S₂ N (fun i : S => W/i.val) w) →
    ∀ X ≥ max N₀ (largeN W), ∃ Y : ℝ, (X:ℝ) ≤ Y ∧ (8/5:ℝ)*Y ≤ (3*W:ℕ)*X ∧
      ∀ M : ℕ, Y≤M → (M:ℝ)≤(8/5:ℝ)*Y → M ∉ ExceptionalMaxima

theorem tree_sieve_gap (k : ℕ) (q : ℕ → ℕ) (hq : ∀ m,100 ≤ q m) (N₀ : ℕ) :
    SieveGapStatement (D q k) (treeW k q) N₀ :=
  canonical_bounded_gap_of_sieve k q hq _ rfl _ (canonicalW_pos k q hq) (treeW_divisible k q)

theorem fixed_bounded_gap_of_sieve (N₀ : ℕ) : SieveGapStatement fixedSet fixedW N₀ :=
  tree_sieve_gap 399 (fun _ => 100) (fun _ => le_rfl) N₀

end Erdos287GapTheory.Constellation
