import Erdos287PrimeTheory.Scheme17ModelPrefix

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000

theorem mertens_short (Y : ℕ) : |MertensR Y| ≤ Y := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ Icc 1 Y, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      exact_mod_cast (abs_moebius_le_one (n:=i))
    _ = _ := by simp

theorem twisted_prefix {u d : ℕ} {X R Q L T C : ℝ} {B : ℕ}
    (pd : 0 < d) (le : (u:ℝ)/d ≤ X)
    (pc : 0 < C) (pl : 0 < L) (pt : 1 ≤ T) (cmp : L ≤ Real.log T)
    (me : ∀ n : ℕ, 1 ≤ n → |MertensR n| *(1+Real.log n)^B ≤ C*n)
    (b : modelMoment d R) (g : modelLog d Q) :
    |∑ i ∈ Icc 1 (u/d), twistedG d i| ≤
      T * X^(3/4:ℝ) * R + C * X / L^B * Q := by
  have nx := le_trans (by positivity : 0 ≤ (u:ℝ)/d) le
  have v := (g (u/d))
  have v' := (le_add_of_nonneg_left (abs_nonneg _)).trans v
  rw [←modelK_mu,mul_comm,sum_mul_Icc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (b (u/d)) (by positivity : 0 ≤ T*X^(3/4:ℝ)))
    (mul_le_mul_of_nonneg_left v' (by positivity : 0 ≤ C*X/L^B)))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  obtain ⟨pj,ju⟩ := mem_Icc.mp hj
  have jf : (1:ℝ) ≤ j := by exact_mod_cast pj
  have jx : (j:ℝ) ≤ X := by
    apply le_trans _ le
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le pd).mp ju
  let m := u/d/j
  have mj : (m:ℝ) ≤ X/j :=
    (nat_ratio_floor (u:=u) pd pj).1.trans (div_le_div_of_nonneg_right le (Nat.cast_nonneg _))
  have id : (∑ i ∈ Icc 1 (u/d/j), (μ : ArithmeticFunction ℝ) i) = MertensR m := by
    simp [MertensR,m]
  rw [id,abs_mul]
  rcases le_total (m:ℝ) T with small|big
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have jt : 1 ≤ X^(3/4:ℝ) / (j:ℝ)^(3/4:ℝ) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact rpow_le_rpow (by positivity) jx (by norm_num)
    calc
      _ ≤ (|modelH d j|+|modelK d j|)*T*1 := by
        rw [mul_one]
        exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
          ((mertens_short m).trans small) (by positivity) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left jt (by positivity :
          0 ≤ (|modelH d j|+|modelK d j|)*T)).trans_eq (by ring)
  · apply le_add_of_nonneg_of_le (by positivity)
    have mp : 1 ≤ m := by exact_mod_cast pt.trans big
    have lo : L ≤ 1+Real.log m := by
      linarith [Real.log_le_log (by linarith : 0 < T) big]
    have bound : |MertensR m| ≤ C*(X/j)/L^B := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl.le lo B)
        (abs_nonneg _)).trans ((me m mp).trans (mul_le_mul_of_nonneg_left mj pc.le))
    exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_eq (by ring)

end
end Erdos287PrimeTheory.Fusion

