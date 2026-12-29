import Erdos287PrimeTheory.SwitchedAsymptotic

/-! The integer square-root cutoff at the log-shaved switched level. -/
open Filter Real Chen.LinearSieve Erdos287PrimeTheory.RoughSieve
open scoped Topology Classical
namespace Erdos287PrimeTheory.Pure47
noncomputable section

/-- The upper sieve is stopped at the integer square root of the
available progression level, so its squared support fits under that level. -/
def upperCut (N : ℕ) : ℕ := ⌊(Chen.caiLuLevel 14 N)^(1/2:ℝ)⌋₊

def upperLevel (N : ℕ) : ℝ := (upperCut N : ℝ)^2

private theorem unrounded_tendsto :
    Tendsto (fun N => (Chen.caiLuLevel 14 N)^(1/2:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (Chen.caiLuLevel_limits 14).1

theorem upperCut_tendsto : Tendsto upperCut atTop atTop :=
  tendsto_nat_floor_atTop.comp unrounded_tendsto

private theorem upperLevel_tendsto : Tendsto upperLevel atTop atTop :=
  (tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_natCast_atTop_atTop.comp upperCut_tendsto)

theorem upperLevel_gt_one : ∀ᶠ N in atTop, 1 < upperLevel N := upperLevel_tendsto.eventually_gt_atTop 1

theorem upperLevel_le_mean : ∀ᶠ N in atTop, upperLevel N ≤ Chen.caiLuLevel 14 N := by
  filter_upwards [(Chen.caiLuLevel_limits 14).1.eventually_ge_atTop 0] with N hn
  have cut : (upperCut N:ℝ) ≤ √(Chen.caiLuLevel 14 N) := by
    rw [sqrt_eq_rpow]
    exact Nat.floor_le (rpow_nonneg hn _)
  exact (sq_le_sq' (by linarith [Nat.cast_nonneg (α:=ℝ) (upperCut N),sqrt_nonneg (Chen.caiLuLevel 14 N)]) cut).trans_eq
    (sq_sqrt hn)

theorem upperCut_le_fourth : ∀ᶠ N in atTop, upperCut N ≤ Chen.switchedCutoff N := by
  have ln := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [ln.eventually_ge_atTop 1,(Chen.caiLuLevel_limits 14).1.eventually_ge_atTop 0] with N hL hd
  change 1 ≤ log (2*(N:ℝ)) at hL
  have np : 0≤2*(N:ℝ) := by positivity
  have up : Chen.caiLuLevel 14 N ≤ (2*(N:ℝ))^(1/2:ℝ) := by
    apply div_le_self (rpow_nonneg np _)
    linarith only [one_le_pow₀ hL (n:=14)]
  have h := rpow_le_rpow hd up (by norm_num : (0:ℝ)≤1/2)
  rw [← rpow_mul np,show (1/2:ℝ)*(1/2) = 1/4 by norm_num] at h
  exact Nat.floor_mono h

theorem upperCut_le_half : ∀ᶠ N in atTop, upperCut N ≤ N/2 := by
  filter_upwards [upperCut_le_fourth,eventually_ge_atTop (10:ℕ)] with N cut hn
  apply cut.trans
  by_contra! h
  have hh := (le_rootCutoff_iff (by decide : 0<4) N _).mp (Nat.succ_le_of_lt h)
  have h1 : 5≤N/2 := by omega
  have h2 : 2*N≤4*(N/2)+2 := by omega
  nlinarith [Nat.le_mul_self (N/2)]

theorem upperCut_log_ratio :
    Tendsto (fun N : ℕ => log (upperCut N) / log N) atTop (𝓝 (1/4:ℝ)) := by
  let t := fun N => (Chen.caiLuLevel 14 N)^(1/2:ℝ)
  have large := (Chen.caiLuLevel_limits 14).1.eventually_gt_atTop 0
  have approx := (Chen.caiLu_log_ratio 14).const_mul (1/2:ℝ)
  have hraw : Tendsto (fun N : ℕ => log (t N) / log N) atTop (𝓝 (1/4:ℝ)) := by
    norm_num1 at approx
    apply approx.congr'
    filter_upwards [large] with N h
    change 1/2*(log (Chen.caiLuLevel 14 N)/log N) = log ((Chen.caiLuLevel 14 N)^(1/2:ℝ))/log N
    rw [log_rpow h]
    ring
  have tiny : Tendsto (fun N : ℕ => log 2/log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have below := hraw.sub tiny
  rw [sub_zero] at below
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' below hraw
  all_goals filter_upwards [unrounded_tendsto.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with N h hn
  all_goals
    obtain ⟨_,h1,h2,_⟩ := log_floor_cutoff_bounds (t N) h
    change log (upperCut N) ≤ log (t N) at h1
    change log (t N) ≤ log (upperCut N)+log 2 at h2
    have lp := log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  · change log (t N)/log N-log 2/log N ≤ log (upperCut N)/log N
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) lp.le
  · exact div_le_div_of_nonneg_right h1 lp.le

/-- In the product variable X = 2N the cutoff still has exponent 1/4. -/
theorem upperCut_log_ratio_product :
    Tendsto (fun N : ℕ => log (upperCut N)/log (2*(N:ℝ))) atTop (𝓝 (1/4:ℝ)) := by
  have ln := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tiny : Tendsto (fun N : ℕ => log 2/log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ln
  have h := upperCut_log_ratio.div ((tendsto_const_nhds (x:=(1:ℝ))).add tiny)
    (by norm_num : (1:ℝ)+0≠0)
  simp only [add_zero,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
  have nr : 1<(N:ℝ) := by exact_mod_cast hn
  have nz := (log_pos nr).ne'
  change (log (upperCut N)/log N)/(1+log 2/log N) = _
  rw [log_mul (by norm_num) (show (N:ℝ)≠0 by linarith)]
  calc
    _ = (log (upperCut N)/log N)/((log 2+log N)/log N) := by rw [add_div,div_self nz,add_comm (log 2/log N) 1]
    _ = _ := div_div_div_cancel_right₀ nz _ _

/-- The integer cutoff and its exact squared level give the same limiting
upper polynomial as the fourth-root scale. -/
theorem upper_rosser {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N in atTop, rosserEval (oddPrimes (upperCut N)) primeDensity (upperCut N+1)
      true (upperLevel N) * log N ≤ 8*ErdosSeriesLimit.twinPrimeConstant+ε := by
  apply Chen.rosser_at_fourth_scale upperCut_tendsto upperCut_log_ratio upperLevel_tendsto _ hε
  simpa only [Function.comp_def,upperLevel,Real.rpow_two] using
    (ContinuousRosser.parameter_power 2).comp upperCut_tendsto

end
end Erdos287PrimeTheory.Pure47

