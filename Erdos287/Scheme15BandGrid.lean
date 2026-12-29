import Erdos287.Scheme15BandDefs

/-! Exact smooth sums furnish the initial grid. Its denominator can later
be multiplied by a prime after one modular correction. -/
namespace Erdos287.Scheme15Band
open Real Finset Filter Scheme14 Scheme14Digit Scheme14Completion Scheme15Completion
noncomputable section
set_option maxHeartbeats 1600000

def Fill (p : ℕ) (V : ℝ) : Prop :=
  ∀ x : ZMod p, ∃ S : Finset ℕ, (∀ j ∈ S, V<2*(j:ℝ) ∧ (j:ℝ)<V) ∧
    ∑ j∈S,(j:ZMod p)⁻¹=x

def Threshold (H : ℝ → ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ℝ, H p ≤ V → V<p → Fill p V

def Grid (W D : ℕ) (a : ℝ) : Prop :=
  ∀ ξ : ℚ, ξ.den ∣ D → a ≤ (ξ:ℝ) → (ξ:ℝ) ≤ 8*κ W →
    ∃ S : Finset ℕ, (∀ n ∈ S, W<2*n ∧ n<W ∧ n ∣ D) ∧ mass S = ξ

theorem smooth_grid : ∀ᶠ W : ℕ in atTop, Grid W (Nat.lcmUpto (cut W)) (κ W) := by
  obtain ⟨C,cp,h⟩ := safe_lists
  filter_upwards [base,rates cp,h,Scheme15Pool.separation] with W b rt ok sp
  have a : Allowed W ∅ := by
    refine ⟨by simp,?_,by simp⟩
    simp only [card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg b.2.1.le (Nat.cast_nonneg _)) (by norm_num)
  obtain ⟨S,sz,prop⟩ := (ok ∅ a).2
  have sub : S ⊆ pool W ∅ := fun z hz => (pool_spec W ∅ z).mpr (prop z hz)
  obtain ⟨pl,ph⟩ := pool_mass b cp (sz.trans (Nat.mul_le_mul_left C (card_le_card sub)))
  intro ξ d xl xh
  obtain ⟨lo,hi,ρ,rp,ru,rare,mean,tail⟩ := rt.2 _ _ pl ph xl xh
  have m := b.1
  have wp : 0 < (W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have card : ((pool W ∅).card:ℝ) ≤ W := by
    have s : pool W ∅ ⊆ range W := fun z hz => mem_range.mpr
      ((pool_spec W ∅ z).mp hz).1.2.2.2.2.2
    exact Nat.cast_le.mpr ((card_le_card s).trans_eq (card_range _))
  have hl (n : ℕ) (hn : n ∈ pool W ∅) : (W:ℝ)/2 ≤ n := by
    have t : (W:ℝ) < 2*n := by exact_mod_cast ((pool_spec W ∅ n).mp hn).1.2.2.2.2.1
    linarith
  let _ : NeZero (Nat.lcmUpto (cut W)) := ⟨Nat.lcmUpto_ne_zero _⟩
  obtain ⟨_,T,hT,eq⟩ := exact_completion_of_fourier_separation wp rt.1 rp ru rare card hl
    (fun n hn => ((pool_spec W ∅ n).mp hn).2) (by simpa only [mass,one_div] using ph)
    lo hi ((grid (Nat.lcmUpto_pos _)).mp d) mean (show (0:ℝ)<1 by norm_num)
    (fun h x y z => by rw [one_mul];exact sp ∅ a h x y z) tail
  refine ⟨T,?_,by simpa only [mass,one_div] using eq⟩
  intro n hn
  obtain ⟨f,g⟩ := (pool_spec W ∅ n).mp (hT hn)
  exact ⟨f.2.2.2.2.1,f.2.2.2.2.2,g⟩

theorem weighted_row {r D t : ℕ} (hr : r.Prime) (ht : 0<t) (dp : 0<D)
    {S : Finset ℕ} (dv : ∀ j ∈ S, j∣D) (nz : ∀ j ∈ S, ¬r ∣ j) :
    ∃ m : ℕ, ((t*D:ℕ):ℚ) * mass (sites t S) = m ∧
      (m : ZMod r) = (D : ZMod r)*∑ j ∈ S, (j : ZMod r)⁻¹ := by
  have : Fact r.Prime := ⟨hr⟩
  refine ⟨∑ j ∈ S, D/j,?_,?_⟩
  · have inj : Function.Injective (fun j : ℕ => t*j) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left ht h
    rw [mass,sites,sum_image inj.injOn,mul_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have jp := Nat.pos_of_dvd_of_pos (dv j hj) dp
    rw [← div_eq_mul_inv,div_eq_iff (by positivity)]
    norm_cast
    rw [mul_left_comm,Nat.div_mul_cancel (dv j hj)]
  · rw [Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    have v : (j : ZMod r) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact nz j hj
    rw [← div_eq_mul_inv,eq_div_iff v,← Nat.cast_mul,Nat.div_mul_cancel (dv j hj)]

end
end Erdos287.Scheme15Band
