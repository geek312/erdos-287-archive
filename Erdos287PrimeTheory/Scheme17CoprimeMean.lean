import Erdos287PrimeTheory.Scheme17CoprimeBasic
import Erdos287.Scheme15BandGrowth

/-! A quantitative bound for the weighted Möbius sum obtained at the
square of the given endpoint. No independent zero-mean hypothesis. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1500000

theorem unit_harmonic (X : ℕ) : (∑ j ∈ Icc 1 X, (1:ℝ)/j) ≤ 1+log X := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log X

private theorem approximation {L : ℕ} (hl : 1 ≤ L) :
    |muOver L| * (L:ℝ)^2 ≤ (L:ℝ)+1+
      |∑ j ∈ Icc 1 L, (MertensR (L^2/j)-MertensR L)| := by
  let D := ∑ n ∈ Icc 1 L, (μ n:ℝ)*((L^2/n:ℕ):ℝ)
  have err : |muOver L * (L:ℝ)^2 - D| ≤ L := by
    unfold D muOver
    rw [sum_mul,← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _ ∈ Icc 1 L, (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        have pos := (mem_Icc.mp hn).1
        have np : (0:ℝ)<n := Nat.cast_pos.mpr pos
        have low : ((L^2/n:ℕ):ℝ) ≤ (L:ℝ)^2/n :=
          (le_div_iff₀ np).mpr (by exact_mod_cast Nat.div_mul_le_self (L^2) n)
        have high : (L:ℝ)^2/n < ((L^2/n:ℕ):ℝ)+1 :=
          (div_lt_iff₀ np).mpr (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ (L^2) pos)
        rw [div_mul_eq_mul_div,mul_div_assoc,← mul_sub,abs_mul,
          abs_of_nonneg (sub_nonneg.mpr low)]
        exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
          (sub_nonneg.mpr low) (by linarith)
      _ = L := by simp
  have id := square_hyperbola hl
  rw [← abs_of_nonneg (sq_nonneg (L:ℝ)),← abs_mul]
  have b := abs_sub_le (muOver L * (L:ℝ)^2) D 0
  rw [sub_zero,sub_zero] at b
  refine b.trans ?_
  have a := abs_sub_le (1:ℝ) 0 (∑ j ∈ Icc 1 L, (MertensR (L^2/j)-MertensR L))
  rw [sub_zero,abs_one,zero_sub,abs_neg,← eq_sub_of_add_eq id] at a
  unfold D at *
  linarith only [a,err]

private theorem tail {L B : ℕ} (hl : 1 ≤ L) (hlg : 1 ≤ log L)
    {C : ℝ} (cp : 0 < C)
    (m : ∀ Y : ℕ, 1 ≤ Y → |MertensR Y| * (1+log Y)^B ≤ C*Y) :
    |∑ j ∈ Icc 1 L, (MertensR (L^2/j)-MertensR L)| * log L^B ≤
      4*C*(L:ℝ)^2*log L := by
  have lp := zero_le_one.trans hlg
  have a (Y : ℕ) (hy : L ≤ Y) : |MertensR Y| * log L^B ≤ C*Y :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lp ((log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hy)).trans
        (le_add_of_nonneg_left zero_le_one)) B) (abs_nonneg _)) (m Y (hl.trans hy))
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg lp B))
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ Icc 1 L, (2*C*(L:ℝ)^2)*(1/j) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      have ge : L ≤ L^2/j := (Nat.le_div_iff_mul_le lo).mpr
        (by rw [sq]; exact Nat.mul_le_mul_left _ hi)
      have jp : (0:ℝ)<j := Nat.cast_pos.mpr lo
      have up : ((L^2/j:ℕ):ℝ) ≤ (L:ℝ)^2/j :=
        (le_div_iff₀ jp).mpr (by exact_mod_cast Nat.div_mul_le_self (L^2) j)
      have u := mul_le_mul_of_nonneg_left up cp.le
      have v := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ge) cp.le
      have h := mul_le_mul_of_nonneg_right
        (abs_sub _ _ : |MertensR (L^2/j)-MertensR L| ≤ _) (pow_nonneg lp B)
      rw [show (2*C*(L:ℝ)^2)*(1/j)=2*(C*((L:ℝ)^2/j)) by ring]
      linarith only [a _ ge,a _ le_rfl,h,u,v]
    _ ≤ _ := by
      rw [← mul_sum]
      have y := (unit_harmonic L).trans (show 1+log L ≤ 2*log L by linarith)
      exact (mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ 2*C*(L:ℝ)^2)).trans_eq
        (by ring)

theorem muOver_small (h : SummatoryMobiusPolylog) (B : ℕ) :
    ∀ᶠ L : ℕ in atTop, |muOver L| * log L ^ B ≤ 1 := by
  obtain ⟨C,cp,m⟩ := h (B+2)
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_log_atTop.comp t).eventually_ge_atTop (1+4*C),
    t.eventually (Erdos287.Scheme15Band.log_powers_small (B+1) 2 1
      (by norm_num) (by norm_num))] with L hl lg small
  change 1+4*C ≤ log L at lg
  change 2*log L^(B+1) ≤ (L:ℝ)^(1:ℝ) at small
  rw [Real.rpow_one] at small
  have hlg : 1 ≤ log L := by linarith
  have lp := zero_lt_one.trans_le hlg
  have p : (1:ℝ) ≤ L := by exact_mod_cast hl
  have q : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have a := mul_le_mul_of_nonneg_right (approximation hl) (pow_nonneg lp.le (B+1))
  have b := tail hl hlg cp m
  rw [pow_succ (log L) (B+1)] at b
  have y := (mul_le_mul_of_nonneg_right (show (L:ℝ)+1 ≤ 2*L by linarith)
    (pow_nonneg lp.le (B+1))).trans (show 2*(L:ℝ)*log L^(B+1) ≤ (L:ℝ)^2 by
      linarith only [mul_le_mul_of_nonneg_left small q.le])
  have z : |muOver L| * (L:ℝ)^2 * log L^(B+1) ≤ (1+4*C)*(L:ℝ)^2 := by
    rw [← mul_assoc] at b
    have u := le_of_mul_le_mul_right b lp
    linarith only [a,u,y]
  have r := z.trans (mul_le_mul_of_nonneg_right lg (sq_nonneg _))
  rw [pow_succ (log L) B] at r
  apply le_of_mul_le_mul_right _ (show 0 < log L * (L:ℝ)^2 by positivity)
  linarith only [r]

end
end Erdos287PrimeTheory.Fusion
