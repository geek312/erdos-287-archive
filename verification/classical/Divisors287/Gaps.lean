import Divisors287.Results
import Divisors287.GapMass

/-! A lower bound for every representation of one. No gap hypothesis.
The two conclusions measure the total packing capacity and the
tradeoff between the number and size of large gaps. -/
namespace Erdos287.ClassicalDI.DivisorBounds
open Denominator Filter
noncomputable section
attribute [local irreducible] sieveDimension M0 groupCount blockSize
set_option maxHeartbeats 1000000

theorem packs :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, M0 ≤ M → ∀ (r : ℕ) (hr : 2 ≤ r)
      (s : Fin r → ℕ), StrictMono s → 1 < s ⟨0,by omega⟩ →
      (∑ i, 1 / (s i:ℝ)) = 1 → M = s ⟨r-1,by omega⟩ →
      c * M ≤ (gapPacking s:ℝ) * Denominator.loss M ^ (17*sieveDimension) := by
  obtain ⟨_,_,_,c,hc,H⟩ := disjoint_pairs
  refine ⟨c,hc,?_⟩
  intro M hm r hr s hs hf ht he
  obtain ⟨_,_,_,H',_,hz⟩ := H M hm
  have u := packing s hr hs hf ht H' he (Threshold.M0_ge_100000.trans hm)
  have h : (1:ℝ) ≤ M := by exact_mod_cast Threshold.M0_pos.trans_le hm
  rw [show 17 * sieveDimension = Denominator.order sieveDimension from
    by unfold Denominator.order; omega]
  exact hz.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast u)
    (pow_nonneg (loss_pos h).le _))

theorem many_gaps {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (r : ℕ) (hr : 2 ≤ r) (s : Fin r → ℕ),
      StrictMono s → 1 < s ⟨0,by omega⟩ →
      (∑ i, 1 / (s i:ℝ)) = 1 → M = s ⟨r-1,by omega⟩ →
      (M:ℝ)^(1-ε) ≤ gapPacking s ∧
      (gapPacking s ≤ excess s) ∧
      gapPacking s ≤ (bigGaps s).card * ((max_gap r s - 1) / 2) := by
  obtain ⟨c,hc,h⟩ := packs
  have hp : 0 < 17*sieveDimension := Nat.mul_pos (by decide) sieveDimension_pos
  filter_upwards [slow hp he hc,eventually_ge_atTop M0] with M hg hm
  intro r hr s hs hf ht e
  refine ⟨?_, packing_excess s, packing_bound s⟩
  have mp : (0:ℝ) < M := by exact_mod_cast Threshold.M0_pos.trans_le hm
  have h' := (h M hm r hr s hs hf ht e).trans
    (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  rw [Real.rpow_sub mp,Real.rpow_one,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [h']

end
end Erdos287.ClassicalDI.DivisorBounds
