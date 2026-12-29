import Erdos287PrimeTheory.ShiftedExceptionalSet
import Erdos287PrimeTheory.ShiftedMajorArcs

namespace Erdos287PrimeTheory.ShiftedPairVariance
open Filter Real
open scoped Classical
noncomputable section

/-- For every positive real saving exponent and every sufficiently large
window, all but O(N/log^A N) central odd shifts give the stated number of
genuine prime pairs. The exceptional set is allowed to depend on N. -/
theorem dyadic_almost_all_odd_shifts (A : ℝ) (_hA : 0<A) :
    ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℤ,
      (E.card:ℝ) ≤ (144*4016^2:ℝ)*N/(log N)^A ∧
      ∀ h : ℤ, Odd h → |(h:ℝ)|≤(N:ℝ)/4 → h∉E →
        ErdosSeriesLimit.twinPrimeConstant/4*N ≤ W_shift N h ∧
        ErdosSeriesLimit.twinPrimeConstant/16*N/(log N)^2 ≤ pairCount N h := by
  let k := ⌈A⌉₊
  have major := eventually_majorArc_lower (2*((k+2)+3)+2) (by omega)
  have finished := central_shifts_of_major_lower k major
  filter_upwards [finished,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with N h hL
  obtain ⟨E,size,good⟩ := h
  change 1≤log (N:ℝ) at hL
  refine ⟨E,size.trans ?_,good⟩
  apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) A)
  simpa only [Real.rpow_natCast,k] using Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil A)

end
end Erdos287PrimeTheory.ShiftedPairVariance