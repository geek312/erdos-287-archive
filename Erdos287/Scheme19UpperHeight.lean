import Erdos287GapTheory.GrowingCap
import Erdos287.Scheme19UpperTranslate

namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}

open private lcmUpTo_eq from Erdos287.SharedBasic

def ceilingLog (m : ℕ) :=
  log 2 + (m:ℝ)^2*((m:ℝ)^2*log 4 + log 4 + 2*log m)

theorem ap_largest_gap (hm : 0 < m) (d : D ≤ 2*m^2) :
    largestGap m D ≤ 4^(m^2)*4*m^2 := by
  have tp := ap_spacing_pos m
  have h : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
  have v : 1 ≤ spacing m*m^2 := Nat.mul_pos tp h
  calc
    _ ≤ spacing m*m^2+spacing m*(2*m^2+m^2) :=
      Nat.add_le_add v (Nat.mul_le_mul_left _ (Nat.add_le_add_right d _))
    _ = spacing m*4*m^2 := by ring
    _ ≤ _ := by rw [spacing,lcmUpTo_eq]; gcongr; exact Erdos287GapTheory.lcmUpto_le_four_pow _

theorem ap_log_site_bound {x : ℕ} (hm : 0 < m) (d : D ≤ 2*m^2)
    (h : x ≤ gapProduct m D) :
    log ((x+largestGap m D:ℕ):ℝ) ≤ ceilingLog m := by
  have t := (ap_gap_prod_bound m D)
  have u := Nat.le_self_pow (show m^2 ≠ 0 by positivity) (largestGap m D)
  have ub : x + largestGap m D ≤ 2*(4^(m^2)*4*m^2)^(m^2) := by
    have q := Nat.pow_le_pow_left (ap_largest_gap hm d) (m^2)
    omega
  have p : 0 < x + largestGap m D := by unfold largestGap; omega
  have w := log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr ub)
  push_cast at w ⊢
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at w
  push_cast at w
  exact w

theorem ap_quartic_bound (hm : 0 < m) : ceilingLog m ≤ 7*(m:ℝ)^4 := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have u : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have v : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have t := log_le_self (Nat.cast_nonneg (α:=ℝ) m)
  have k : (m:ℝ)^2 * log 4 + log 4 + 2*log m ≤ 6*(m:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_left v (sq_nonneg (m:ℝ))]
  unfold ceilingLog
  linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (m:ℝ)),Real.log_two_lt_d9,
      one_le_pow₀ h (n:=4)]

theorem ap_quartic_limit {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ceilingLog m ≤ (log 4+ε)*(m:ℝ)^4 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (5/ε))]
    with m hm h
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have y : 5 ≤ (m:ℝ)*ε := (div_le_iff₀ pos).mp h
  have v : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have k : log 4 + 2*log m ≤ 4*(m:ℝ) :=
    by linarith [log_le_self (Nat.cast_nonneg (α:=ℝ) m)]
  unfold ceilingLog
  linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (m:ℝ)),Real.log_two_lt_d9,
    one_le_pow₀ a (n:=3),mul_le_mul_of_nonneg_right y (show (0:ℝ) ≤ (m:ℝ)^3 by positivity)]

end
end Erdos287.Scheme19Upper
