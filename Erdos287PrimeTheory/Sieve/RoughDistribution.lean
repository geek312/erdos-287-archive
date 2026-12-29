import Erdos287PrimeTheory.Distribution

/-! Uniform prime-weight Bombieri–Vinogradov estimates for the odd shift. -/
open Filter Finset Erdos287MajorArcs Erdos287Medium
open scoped Topology Classical
namespace Erdos287PrimeTheory
noncomputable section

/-- The aggregate odd-modulus dyadic progression error is negligible at
any fixed exponent below one half on the sieve's N/log N scale. -/
theorem dyadic_bv_remainder {β η : ℝ} (hβ : 0 < β) (hβ' : β < 1/2) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (∑ b ∈ Icc 1 ⌊(N:ℝ)^β⌋₊, errorAP N b) ≤ η*N/Real.log N := by
  obtain ⟨C,hC,H⟩ := dyadic_mean_of_level prime_distribution_half hβ
    (show β < (β+1/2)/2 by linarith) (show (β+1/2)/2 < 1/2 by linarith) 2 (by decide)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H,hl.eventually_ge_atTop (C/η),eventually_gt_atTop (1:ℕ)] with N hN hlarge hn
  have hp : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hn)
  apply hN.trans
  have hlarge' : C ≤ η*Real.log N := by
    have hh := (div_le_iff₀ hη).mp hlarge
    simpa only [Function.comp_apply,mul_comm η] using hh
  rw [sq,← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_right hlarge' (Nat.cast_nonneg (α:=ℝ) N)]

end
end Erdos287PrimeTheory
