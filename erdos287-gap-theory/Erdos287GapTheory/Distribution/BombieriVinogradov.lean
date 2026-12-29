import Erdos287PrimeTheory.Vendor.Medium
import Erdos287GapTheory.Distribution.Donor.E287Siegel
import Erdos287GapTheory.Distribution.Donor.E287Vaughan
import Erdos287GapTheory.Distribution.Donor.E287Character
import Erdos287GapTheory.Distribution.Donor.E287Abel

namespace Erdos287GapTheory
open ElliottHalberstamConjecture
def HasPrimeDistributionLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A

theorem primeCountingBV : ∀ θ : ℝ, θ < 1/2 → HasPrimeDistributionLevel θ :=
  OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.main
    (OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1.main E287Character.OMA.solution
      (OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1.main E287Siegel.OMA.solution E287Vaughan.OMA.solution))
    E287Abel.OMA.solution

theorem unconditional_level_half {ε : ℝ} (hε : 0 < ε) :
    HasPrimeDistributionLevel (1/2 - ε) := primeCountingBV _ (by linarith)
/-- A distribution bound with supplied numerical functions for the constant
and the starting point, suitable as data in an effective argument. -/
structure EffectiveDistributionLevel (θ : ℝ) where
  constant : ℝ → ℝ
  start : ℝ → ℕ
  positive : ∀ A > 0, 0 < constant A
  bound : ∀ A > 0, ∀ x : ℕ, start A ≤ x → 2 < x →
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ)^θ⌋₊, E x q ≤ constant A * x / Real.log x ^ A

open Filter Finset OAI.LargePrimeGaps
open scoped Topology
theorem endpoint_polynomial (θ A : ℝ) (hθ : θ < 1/2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∑ b ∈ Icc 1 ⌊x^θ⌋₊, (endpointError x b : ℝ) ≤ C*x*(Real.log x)^(-A) := by
  have bv : OAI.LargePrimeGaps.BombieriVinogradov := OAI.LargePrimeGaps.bombieriVinogradov
  obtain ⟨B,hB,C,hC,x₀,hx₀,H⟩ := bv A hA
  refine ⟨C,hC,?_⟩
  have hs : 0 < 1/2-θ := by linarith
  filter_upwards [eventually_ge_atTop x₀, (isLittleO_log_rpow_rpow_atTop B hs).bound
    (show (0 : ℝ) < 1 by norm_num)] with x hx hlog
  have hx1 : 1 < x := hx₀.trans_le hx
  have hxpos : 0 < x := by linarith
  have hL := Real.log_pos hx1
  have hpow : (Real.log x)^B ≤ x^(1/2-θ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _),one_mul] using hlog
  have hcut : x^θ ≤ x^(1/2:ℝ)*(Real.log x)^(-B) := by
    rw [Real.rpow_neg hL.le,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL B)).mpr
    calc
      _ ≤ x^θ * x^(1/2-θ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxpos.le _)
      _ = _ := by rw [← Real.rpow_add hxpos]; ring_nf
  apply le_trans _ (H x hx)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right (Nat.floor_mono hcut)
  · exact fun b _ _ => NNReal.coe_nonneg _


end Erdos287GapTheory
