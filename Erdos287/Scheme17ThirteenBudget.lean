import Erdos287.Scheme15TrialDefs
import Erdos287.Scheme13FarPresieve

/-! A common loss bound across the three numerical sieve shapes. -/
namespace Erdos287.Scheme17ThirteenSupply
open Scheme15Trial
open Real Scheme12FarCDF Scheme13FarPresieve
noncomputable section

def floorMass : ℝ := exp (-(dy 90000))

def ratioCost (K : ℕ) : ℝ := 4 * 2^(15*K) / floorMass^2

theorem floorMass_pos : 0 < floorMass := Real.exp_pos _
theorem ratioCost_pos (K : ℕ) : 0 < ratioCost K := by
  have := floorMass_pos
  unfold ratioCost
  positivity

private theorem basic : 1000000 ≤ dy 12000 :=
  (show 1000000 ≤ dy 20 by norm_num [dy]).trans (dy_mono (by decide))

private theorem product_bound {K : ℕ} (hk : (K:ℝ) ≤ dy 12000) :
    (K:ℝ) * log (dy 12001) ≤ dy 24001 := by
  refine le_trans (mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (dy_pos 12001)).trans (sub_le_self _ zero_le_one))
    (Nat.cast_nonneg K)) ?_
  exact (mul_le_mul_of_nonneg_right hk (dy_pos _).le).trans_eq (dy_add 12000 12001)

theorem floorMass_le {K P : ℕ} (hk : (K:ℝ) ≤ dy 12000)
    (hp : 0 < P) (hl : log P ≤ dy 82000) :
    floorMass ≤ 1 / (20000 * (P:ℝ) * dy 12001^K) := by
  have dp := dy_pos 12001
  have hP : (0:ℝ) < P := by positivity
  rw [floorMass, Real.exp_neg, ← one_div]
  have aa := mul_pos (by norm_num : (0:ℝ)<20000) hP
  have bb := pow_pos dp K
  apply one_div_le_one_div_of_le (mul_pos aa bb)
  rw [← Real.log_le_iff_le_exp (mul_pos aa bb), Real.log_mul aa.ne' bb.ne',
    Real.log_mul (by norm_num) hP.ne', Real.log_pow]
  have a : log 20000 ≤ dy 82000 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20000)).trans
    ((show (20000:ℝ)-1 ≤ 1000000 by norm_num).trans (basic.trans (dy_mono (by decide))))
  have b : (K:ℝ)*log (dy 12001) ≤ dy 82001 := (product_bound hk).trans (dy_mono (by decide))
  refine (add_le_add ((add_le_add a hl).trans_eq (dy_double 82000)) b).trans ?_
  rw [dy_double]
  exact dy_mono (by decide)

theorem c_budget {K : ℕ} (hk₀ : 0 < K) (hk : (K:ℝ) ≤ dy 12000) :
    c * (ratioCost K * (K:ℝ)^2) ≤ (1/1000000:ℝ)^2 := by
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr hk₀
  have a : log 4 ≤ dy 12000 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)).trans
    ((by norm_num : (4:ℝ)-1 ≤ 1000000).trans basic)
  have b : log 1000000 ≤ dy 12000 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)).trans
    ((sub_le_self _ zero_le_one).trans basic)
  have f : log K ≤ dy 12000 :=
    (log_le_sub_one_of_pos kp).trans ((sub_le_self _ zero_le_one).trans hk)
  have u : ((15*K:ℕ):ℝ)*log 2 ≤ 15*dy 12000 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])).trans
      (mul_le_mul_of_nonneg_left hk (by norm_num))
  have ma : 25*dy 12000 ≤ dy 90000 := by
    refine (mul_le_mul_of_nonneg_right (show (25:ℝ) ≤ dy 5 by norm_num [dy]) (dy_pos _).le).trans ?_
    rw [dy_add]
    exact dy_mono (by decide)
  have mb : 4*dy 90000 ≤ dy 100000 := by
    rw [show (4:ℝ) = dy 2 by norm_num [dy],dy_add]
    exact dy_mono (by decide)
  have pp := floorMass_pos
  have cc := c_pos
  have pa := mul_pos (ratioCost_pos K) (pow_pos kp 2)
  have pb := mul_pos (by norm_num : (0:ℝ)<4) (pow_pos (by norm_num : (0:ℝ)<2) (15*K))
  rw [← Real.log_le_log_iff (mul_pos cc pa) (by norm_num),
    Real.log_mul cc.ne' pa.ne', Real.log_mul (ratioCost_pos K).ne' (pow_pos kp 2).ne', ratioCost,
    Real.log_div pb.ne' (pow_pos pp 2).ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_div (by norm_num) (by norm_num),Real.log_one,
    show log floorMass = -dy 90000 by exact Real.log_exp _,
    show log c = -dy 100000 by exact Real.log_exp _]
  rw [Nat.cast_ofNat]
  linarith only [a,b,f,u,ma,mb,dy_pos 12000,dy_pos 90000]

end
end Erdos287.Scheme17ThirteenSupply
