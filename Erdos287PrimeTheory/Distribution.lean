import Erdos287PrimeTheory.MobiusDuality

/-! Unconditional specialization of the divisor duality to every fixed power below one half.
The endpoint prime-power conversion adapts the argument of open-math-agents PR 221187.
-/

open Filter Finset
open scoped Topology Classical
namespace Erdos287PrimeTheory
open Erdos287Medium Erdos287MediumDistribution Erdos287ShortArithmetic Erdos287MajorArcs

/-- Bombieri–Vinogradov for primes with the uniform quantifiers of the conditional theorem. -/
theorem prime_distribution_half : HasPrimeDistributionLevel (1/2) := by
  intro β _ hβ A hA
  obtain ⟨C,hC,H⟩ := endpoint_polynomial β (A:ℝ) hβ (by exact_mod_cast hA)
  refine ⟨1+C,by linarith,?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ)
    (show 0 < 1/2-β by linarith)).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [H,hsmall,eventually_gt_atTop (1:ℝ)] with x hsum hlog hx
  intro a ha
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hb : (Real.log x)^(A+1) ≤ (1/2)*x^(1/2-β) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hlog
  have hQ : (⌊x^β⌋₊ : ℝ) ≤ x^β := Nat.floor_le (by positivity)
  have hc : x^β * Real.sqrt x * x^(1/2-β) = x := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx0,← Real.rpow_add hx0]
    ring_nf
    simp
  have herr : (⌊x^β⌋₊ : ℝ)*(2*Real.sqrt x*Real.log x) ≤ x/(Real.log x)^A := by
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    calc
      _ ≤ x^β*(2*Real.sqrt x*Real.log x)*(Real.log x)^A := by gcongr
      _ = 2*(x^β*Real.sqrt x)*(Real.log x)^(A+1) := by rw [pow_succ]; ring
      _ ≤ 2*(x^β*Real.sqrt x)*((1/2)*x^(1/2-β)) := by gcongr
      _ = x := by linarith only [hc]
  rw [Real.rpow_neg hl.le,Real.rpow_natCast,← div_eq_mul_inv] at hsum
  apply (prime_endpoint_sum x hx.le _ a (fun b h => ha b (mem_Icc.mp h).1)).trans
  calc
    _ ≤ x/(Real.log x)^A + C*x/(Real.log x)^A := add_le_add herr hsum
    _ = _ := by ring

/-- Every intermediate cutoff below the assumed level captures the same limiting mass. -/
theorem short_cutoff_limit_below_level {θ σ : ℝ} (level : HasPrimeDistributionLevel θ)
    (hθ : θ ≤ 1) (hσ : 0 < σ) (hgap : σ < θ) :
    Tendsto (fun N : ℕ => below N ((N:ℝ)^σ)/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) := by
  let ε := (θ-σ)/3
  let γ := (2*θ+σ)/3
  have he := cutoff_error_of_distribution (σ:=σ) (ε:=ε) (γ:=γ) level (by linarith)
    (by dsimp [ε]; linarith) (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
    (by dsimp [ε,γ]; linarith) (by dsimp [γ]; linarith)
    (fun N : ℕ => (N:ℝ)^σ) (Eventually.of_forall (fun N => ⟨by positivity,le_rfl⟩))
  have ha := arithmetic_main_limit
    (Erdos287Mobius.v_zero_limit OAI.LargePrimeGaps.bombieriVinogradov)
    (Erdos287Mobius.v_one_limit OAI.LargePrimeGaps.bombieriVinogradov)
  have hu : Tendsto (fun N : ℕ => ⌊(N:ℝ)^σ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [Function.comp_def,Pi.add_apply,sub_add_cancel,zero_add,
    mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using he.add ((ha.comp hu).div_const (2:ℝ))

/-- The complementary twist can be restricted unconditionally to any fixed exponent above 1/2. -/
theorem unconditional_mobius_duality {σ : ℝ} (hs : 0 < σ) (hσ : σ < 1/2) :
    Tendsto (fun N : ℕ => primePairWeight N/N - ErdosSeriesLimit.twinPrimeConstant +
      TwistedShortDivisorSum N (2*(N:ℝ)^(1-σ))/N) atTop (𝓝 0) := by
  have h := (short_cutoff_limit_below_level prime_distribution_half (by norm_num) hs hσ).sub_const
    ErdosSeriesLimit.twinPrimeConstant
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have he := primePairWeight_add_twist N (y:=(N:ℝ)^σ) (K:=2*(N:ℝ)^(1-σ))
    (by positivity) (by positivity)
    (by rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one])
  rw [← he, add_div]
  ring

end Erdos287PrimeTheory
