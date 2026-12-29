import Erdos287.Scheme16MultiRates

/-! Deleting k sites costs at most k units of squared distance for each frequency. -/
namespace Erdos287.Scheme16Multi
open Real Finset Filter Scheme14 Scheme14Digit Scheme14Completion Scheme15Completion Scheme15Band
noncomputable section
set_option maxHeartbeats 1800000

theorem free_smooth_grid (k : ℕ) : ∀ᶠ W : ℕ in atTop, FreeGrid k W (Nat.lcmUpto (cut W)) (κ W) := by
  obtain ⟨C,cp,h⟩ := safe_lists
  have lt := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/60)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [base,half_rates (show 0 < 2*C by positivity),h,Scheme15Pool.separation,
      eventually_ge_atTop (2*C*k),lt.eventually_ge_atTop (2*k)]
    with W b rt ok sp large power F small
  change 2*(k:ℝ) ≤ (W:ℝ)^((11:ℝ)/60) at power
  have a : Allowed W ∅ := by
    refine ⟨by simp,?_,by simp⟩
    simp only [card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg b.2.1.le (Nat.cast_nonneg _)) (by norm_num)
  obtain ⟨S,sz,prop⟩ := (ok ∅ a).2
  have sub : S ⊆ pool W ∅ := fun z hz => (pool_spec W ∅ z).mpr (prop z hz)
  obtain ⟨pl,ph⟩ := retained_mass b cp
    (sz.trans (Nat.mul_le_mul_left C (card_le_card sub))) large small
  intro ξ d xl xh
  obtain ⟨lo,hi,ρ,rp,ru,rare,mean,tail⟩ := rt.2 _ _ pl ph xl xh
  have m := b.1
  have wp : 0 < (W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have card : ((pool W ∅ \ F).card:ℝ) ≤ W := by
    have s : pool W ∅ \ F ⊆ range W := fun z hz => mem_range.mpr
      ((pool_spec W ∅ z).mp (mem_sdiff.mp hz).1).1.2.2.2.2.2
    exact Nat.cast_le.mpr ((card_le_card s).trans_eq (card_range _))
  have hl (n : ℕ) (hn : n ∈ pool W ∅ \ F) : (W:ℝ)/2 ≤ n := by
    have t : (W:ℝ) < 2*n := by exact_mod_cast ((pool_spec W ∅ n).mp (mem_sdiff.mp hn).1).1.2.2.2.2.1
    linarith
  let _ : NeZero (Nat.lcmUpto (cut W)) := ⟨Nat.lcmUpto_ne_zero _⟩
  obtain ⟨_,T,hT,eq⟩ := exact_completion_of_fourier_separation wp rt.1 rp ru rare card hl
    (fun n hn => ((pool_spec W ∅ n).mp (mem_sdiff.mp hn).1).2) (by simpa only [mass,one_div] using ph)
    lo hi ((grid (Nat.lcmUpto_pos _)).mp d) mean (show (0:ℝ)<1/2 by norm_num)
    (fun h x y z => by
      linarith only [sp ∅ a h x y z, energy_loss (pool W ∅) h small,power]) tail
  refine ⟨T,?_,by simpa only [mass,one_div] using eq,?_⟩
  · intro n hn
    obtain ⟨f,g⟩ := (pool_spec W ∅ n).mp (mem_sdiff.mp (hT hn)).1
    exact ⟨f.2.2.2.2.1,f.2.2.2.2.2,g⟩
  exact disjoint_left.mpr (fun _ hn => (mem_sdiff.mp (hT hn)).2)

def pull (d : ℕ) (F : Finset ℕ) := F.image (· / d)

theorem pull_card {F : Finset ℕ} {k : ℕ} (small : F.card ≤ k) (d : ℕ) :
    (pull d F).card ≤ k := card_image_le.trans small

theorem pull_disjoint {d : ℕ} {F U : Finset ℕ} (dp : 0 < d)
    (avoid : Disjoint U (pull d F)) : Disjoint (U.image (d*·)) F := by
  refine disjoint_left.mpr ?_
  intro n hn nf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  exact disjoint_left.mp avoid hj (mem_image.mpr ⟨_,nf,Nat.mul_div_cancel_left _ dp⟩)

end
end Erdos287.Scheme16Multi
