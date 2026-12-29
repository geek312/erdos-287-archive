import Erdos287.Scheme19UpperResidues

namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}

open Scheme18AP ArithmeticFunction

theorem ap_radix_theta_step (R : Rows m) (ratio : R.B = m*R.A) :
    Chebyshev.theta ((m^2/2:ℕ):ℝ) ≤ Real.log R.B := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,←vonMangoldt_sum]
  apply le_trans (b:=∑ p ∈ (m^2/2).primesLE, vonMangoldt p)
  · exact le_of_eq (sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2).symm)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p h
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
  have d := ap_radix_obstruction R ratio hp (by omega)
  exact Nat.mem_divisors.mpr ⟨(hp.dvd_mul.mp d).elim
    (fun t => by rw [ratio];exact dvd_mul_of_dvd_right t _) id,R.b.ne'⟩

theorem ap_radix_step_lower {δ : ℝ} (dp : 0 < δ) (du : δ ≤ 1/10) :
    ∀ᶠ m : ℕ in atTop, ∀ R : Rows m, R.B = m*R.A →
      (1-2*δ)*(m:ℝ)^2 ≤ Real.log ((R.A*R.B:ℕ):ℝ) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t2 : Tendsto (fun m : ℕ => m^2/2) atTop atTop :=
    tendsto_atTop_mono' atTop (show ∀ᶠ m : ℕ in atTop, id m ≤ m^2/2 by
      filter_upwards [eventually_ge_atTop 2] with m h
      have : 2*m ≤ m^2 := by nlinarith
      simp only [id_eq]; omega) tendsto_id
  filter_upwards [t2.eventually (Scheme10Mass.theta_error dp), t.eventually_ge_atTop (10/δ),
    eventually_ge_atTop 10] with m ht hm hn R ratio
  have h : (10:ℝ) ≤ m := by exact_mod_cast hn
  have mp : (0:ℝ) < m := by linarith
  have md : 10 ≤ δ*m := by linarith [(div_le_iff₀ dp).mp hm]
  have left := ap_radix_theta_step R ratio
  have rect : (m:ℝ)^2 ≤ 2*↑(m^2/2:ℕ)+2 := by
    exact_mod_cast (show m^2 ≤ 2*(m^2/2)+2 by omega)
  have estimate : (1-δ)*((m:ℝ)^2-2) ≤ 2*Real.log R.B := by
    linarith only [left,(abs_le.mp ht).1,
      mul_le_mul_of_nonneg_left rect (by linarith : 0 ≤ 1-δ)]
  have ap : (0:ℝ) < R.A := Nat.cast_pos.mpr R.a
  have bp : (0:ℝ) < R.B := Nat.cast_pos.mpr R.b
  have decomp : Real.log R.B = Real.log m + Real.log R.A := by
    rw [ratio,Nat.cast_mul,log_mul mp.ne' ap.ne']
  rw [Nat.cast_mul,log_mul ap.ne' bp.ne']
  linarith only [decomp,estimate,h,dp,log_le_self mp.le,mul_le_mul_of_nonneg_right md mp.le]

theorem ap_radix_common_lower {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ R : Rows m, R.B = m*R.A → ∀ L : ℕ, 0 < L →
      (∀ z ∈ pairs m, R.h z ∣ L) →
      Real.log (R.h (0,0)) + (1/2-ε)*(m:ℝ)^4 ≤ Real.log L := by
  let δ := min (1/10:ℝ) (ε/3)
  have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  have de : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  have du : δ ≤ 1/10 := min_le_left _ _
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ap_radix_step_lower dp du,elementary_scale,t.eventually_ge_atTop (3/δ)]
    with m h ⟨mp,_,small⟩ hm R ratio L lp common
  have mv : (100:ℝ) ≤ m := by exact_mod_cast mp
  have md : 3 ≤ δ*m := by linarith [(div_le_iff₀ dp).mp hm]
  have h₁ : (1/2-δ)*(m:ℝ)^2 ≤ ((m:ℝ)-1)^2/2-2*m := by
    linarith [mul_le_mul_of_nonneg_right md (Nat.cast_nonneg (α:=ℝ) m)]
  have h₂ := h R ratio
  have pos : 0 ≤ (1-2*δ)*(m:ℝ)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have str := mul_le_mul h₁ h₂ pos (by nlinarith)
  have err : 3*Real.log m+(Real.log m)^2 ≤ δ*(m:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_right md (Nat.cast_nonneg (α:=ℝ) m)]
  linarith only [str,gap_to_multiplier R (by omega) lp common,
    mul_le_mul_of_nonneg_left err (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right de (show 0 ≤ (m:ℝ)^4 by positivity),
    show 0 ≤ δ^2*(m:ℝ)^4 by positivity]

end
end Erdos287.Scheme19Upper
