import verification.entropy.Scheme13AbelCharge
import verification.entropy.Scheme13IteratedScale

/-! Prime charges at all cofactor scales, with leading coefficient one. -/
namespace Erdos287.Scheme13PrimeBudget
open Real Finset Scheme11Entropy Scheme13AbelCharge Scheme13LogCharge Scheme13IteratedScale
noncomputable section
set_option maxHeartbeats 1000000
variable {t p : ℕ} {L y W : ℝ}

theorem log_charge (ht : 1 < t) (hp : p ∈ large t 1) :
    log t - log (log t) ≤ log p := by
  have tp : 0 < (t:ℝ) := by positivity
  have ll := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
  have u := (mem_filter.mp hp).2
  rw [← log_div tp.ne' ll.ne']
  apply log_le_log (by positivity)
  exact le_of_not_gt (fun v => u.not_ge (Nat.le_floor v.le))

theorem comparison (ht : 1 < t) (hl : 1 ≤ log t) (hy : 1 ≤ log (log t)) :
    (log t-log (log t)) * (∑ p ∈ large t 1, ((t/p:ℕ):ℝ) * cost (t/p)) ≤
      t*(log (log (log t)) + 5) := by
  have pr (p : ℕ) (hp : p ∈ large t 1) := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have z := abel (by omega : 0 < t) (Nat.floor_pos.mpr hl) pr (fun _ hp => cap ht hp)
  have u := log_le_log (by have : 0 < ⌊log t⌋₊ := Nat.floor_pos.mpr hl
                           positivity : 0 < (⌊log t⌋₊:ℝ)) (Nat.floor_le (zero_le_one.trans hl))
  have d := log_le_log (add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg ⌊log t⌋₊))
    (show 1+log ⌊log t⌋₊ ≤ 2*log (log t) by linarith)
  rw [log_mul (by norm_num) (by linarith : log (log t) ≠ 0)] at d
  refine le_trans ?_ (z.trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) t)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mass,← mul_assoc,mul_comm (log t-_)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_charge ht hp)
    (Nat.cast_nonneg _)) (positive _).le

theorem convert_logs (hl : 1 ≤ L) (hy : 1 ≤ log L)
    (h : 128 ≤ log (log L)) :
    1+L ≤ (1+1/log (log L))*(L-log L) := by
  have l : 0 < L := by linarith
  have y : 0 < log L := by linarith
  have w : 0 < log (log L) := by linarith
  have d := log_le_sub_one_of_pos y
  have z := pow_div_factorial_le_exp (log L) y.le 3
  rw [exp_log l] at z
  norm_num [Nat.factorial] at z
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  rw [← sub_le_iff_le_add',le_div_iff₀ w]
  have a : 12*(log L)^2 ≤ (log L)^3 := by
    rw [show (log L)^3 = log L*(log L)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  nlinarith only [z,a,hy,mul_le_mul_of_nonneg_left d (show 0 ≤ 1+log L by linarith),
    sq_nonneg (log L-1)]

theorem sharp (ht : 1 < t) (hl : 1 ≤ log t) (hy : 1 ≤ log (log t))
    (h : 128 ≤ log (log (log t))) :
    (1+log t)*(∑ p ∈ large t 1, ((t/p:ℕ):ℝ) * cost (t/p)) ≤
      t * (log (log (log t))+7) := by
  let w := log (log (log t))
  have hw : 128 ≤ w := h
  have wp : 0 < w := by linarith
  have e : (1+1/w)*(w+5) ≤ w+7 := by field_simp; linarith
  have a := comparison ht hl hy
  have u := convert_logs hl hy h
  refine (mul_le_mul_of_nonneg_right u (sum_nonneg (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (positive _).le))).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left a (show 0 ≤ 1+1/w by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (by positivity)

end
end Erdos287.Scheme13PrimeBudget
