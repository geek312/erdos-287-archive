import Erdos287.Scheme16CensusPrime

/-! From the prime reciprocal sum to the first-order proportion. The remainder here is uniform even when the ratio grows. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

variable {M : ℕ} {Y T : ℝ}

theorem main_weight (w : Window M T) (sq : 2 ≤ √(M:ℝ)) :
    |weight M ((M:ℝ)/T) - log T/log M| ≤ 32/log M := by
  have mp := zero_lt_one.trans w.mp
  have tp := zero_lt_one.trans_le w.tl
  have xp := log_pos w.mp
  have band := freq_estimate w.mp sq w.sq (div_le_self mp.le w.tl)
  have small := w.small
  have yp : 0 < log M - log T := by linarith
  have lp : 0 ≤ (log M)⁻¹ := (inv_pos.mpr xp).le
  rw [log_div mp.ne' tp.ne'] at band
  have f := log_le_sub_one_of_pos (div_pos yp xp)
  have g := log_le_sub_one_of_pos (div_pos xp yp)
  rw [log_div yp.ne' xp.ne'] at f
  rw [log_div xp.ne' yp.ne'] at g
  have lo : log T / log M ≤ log (log M)-log (log M-log T) := by
    rw [sub_div,div_self xp.ne'] at f
    linarith only [f]
  have hi : log M/(log M-log T)-1 ≤ (log T+2)/log M := by
    rw [div_sub_one yp.ne',div_le_div_iff₀ yp xp]
    nlinarith only [w.sm,small]
  rw [add_div] at hi
  rw [abs_le] at band ⊢
  simp only [div_eq_mul_inv] at band lo hi g ⊢
  constructor <;> linarith only [band,lo,hi,g,lp]

theorem sqrt_weight (mp : 1 < (M:ℝ)) (sq : 2 ≤ √(M:ℝ)) :
    weight M (√(M:ℝ)) ≤ 694/1000 + 30/log M := by
  have p := zero_lt_one.trans mp
  have y := sq_sqrt p.le
  have b := freq_estimate mp sq le_rfl (show √(M:ℝ) ≤ (M:ℝ) by nlinarith)
  rw [log_sqrt p.le,log_div (log_pos mp).ne' (by norm_num)] at b
  linarith only [(abs_le.mp b).2,log_two_lt_d9]

end
end Erdos287.Scheme16Census
