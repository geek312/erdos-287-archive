import Erdos287.Scheme19APResidues

namespace Erdos287.Scheme19AP
open Finset Filter Real Scheme18AP
noncomputable section
set_option maxHeartbeats 1500000

theorem common_asymptotic {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ R : Rows m, ∀ L : ℕ, 0 < L →
      (∀ z ∈ pairs m, R.h z ∣ L) →
      log (R.h (0,0)) + (1-ε)*(m:ℝ)^3 ≤ log L := by
  let δ := min (1/4:ℝ) (ε/6)
  have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  have de : 6*δ ≤ ε := by linarith [show δ ≤ ε/6 from min_le_right _ _]
  have du : δ ≤ 1/4 := min_le_left _ _
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t2 : Tendsto (fun m : ℕ => 2*m-2) atTop atTop :=
    tendsto_atTop_mono' atTop (show ∀ᶠ m : ℕ in atTop, id m ≤ 2*m-2 by
      filter_upwards [eventually_ge_atTop 2] with m h; simp;omega) tendsto_id
  filter_upwards [t2.eventually (Scheme10Mass.theta_error dp), t.eventually_ge_atTop (7/δ),
    (tendsto_log_atTop.comp t).eventually_ge_atTop 1, eventually_ge_atTop 10,
    t.eventually (Scheme15Band.log_powers_small 2 (1/δ) 1 (by positivity) (by norm_num))]
    with m ht hm hl hn hv R L lp common
  change 1 ≤ log m at hl
  change 7/δ ≤ (m:ℝ) at hm
  have h : (10:ℝ) ≤ m := by exact_mod_cast hn
  rw [rpow_one,one_div,inv_mul_le_iff₀ dp] at hv
  have small : 3*log m+(log m)^2 ≤ 4*δ*m := by nlinarith [sq_nonneg (log m-1)]
  simp only [Nat.cast_sub (by omega : 2 ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat] at ht
  have ht' := doubled_theta R
  rw [Nat.cast_sub (by omega : 2 ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat] at ht'
  have step : 2*(1-δ)*((m:ℝ)-1) ≤ log ((R.A*R.B:ℕ):ℝ) := by
    linarith only [ht',(abs_le.mp ht).1]
  have shape : 0 ≤ ((m:ℝ)-1)^2/2-2*m := by nlinarith
  have ample := mul_le_mul_of_nonneg_left step shape
  have err := mul_le_mul_of_nonneg_left small (sq_nonneg (m:ℝ))
  have l := gap_to_multiplier R (by omega) lp common
  have md : 7 ≤ δ*m := by linarith [(div_le_iff₀ dp).mp hm]
  have rem : 0 ≤ (1-δ)*(7*m-1:ℝ) := mul_nonneg (by linarith) (by linarith)
  linarith only [ample,err,l,rem,mul_le_mul_of_nonneg_right md (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right de (show 0 ≤ (m:ℝ)^3 by positivity),
    show 0 ≤ δ*(m:ℝ)^2 by positivity]

end
end Erdos287.Scheme19AP
