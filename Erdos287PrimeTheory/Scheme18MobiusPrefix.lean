import Erdos287PrimeTheory.Scheme18MobiusSeries
import Erdos287PrimeTheory.Scheme18MobiusVertical
import Erdos287PrimeTheory.Scheme17Summatory

namespace Erdos287PrimeTheory.Fusion
open OAI.LargePrimeGaps Finset Real Filter
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1200000

theorem mu_weighted (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 < x → 1 ≤ log x →
      ‖weightedPrefix muSeq x‖ ≤ D*x^2/(log x)^n := by
  obtain ⟨C,hC,b⟩ := Gmu_mellinInv_bound n
  refine ⟨C * exp 1,by positivity,?_⟩
  intro x hx hl
  have xp := zero_lt_one.trans hx
  have l := log_pos hx
  have lo : 1 < 1+1/log x := by linarith [one_div_pos.mpr l]
  have hi : 1+1/log x ≤ 2 := by linarith [one_div_le_one_div_of_le zero_lt_one hl]
  rw [weightedPrefix_eq_mul_rieszSum _ xp,mu_mellin lo xp,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos xp]
  apply (mul_le_mul_of_nonneg_left (b _ _ lo.le hi hx) xp.le).trans_eq
  rw [rpow_one_add_inv_log hx];ring

theorem mu_unsmoothing (B : ℕ) {D : ℝ} (dp : 0 < D)
    (bound : ∀ x : ℝ, 1 < x → 1 ≤ log x →
      ‖weightedPrefix muSeq x‖ ≤ D*x^2/(log x)^(B+(B+2)))
    {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, muSeq n‖ * (log x)^B ≤ (5*D+1+B.factorial)*x := by
  let L := log x
  let h := x/L^(B+2)
  have lp : 0 < L := log_pos hx
  have xp : 0 < x := zero_lt_one.trans hx
  have hp : 0 < h := by unfold h;positivity
  have h1 : h ≤ x := div_le_self xp.le (one_le_pow₀ hl)
  have ly : L ≤ log (x+h) := log_le_log xp (by linarith)
  have by' : ‖weightedPrefix muSeq (x+h)‖ ≤ D*(2*x)^2/L^(B+(B+2)) := by
    apply (bound _ (by linarith) (hl.trans ly)).trans
    gcongr
    linarith
  have u := prefix_unsmoothing xp.le hp zero_le_one muSeq 0 (fun n _ => muSeq_norm n)
  simp only [zero_mul,zero_div,sub_zero,mul_one,norm_zero,add_zero] at u
  have lfac : L^B ≤ x*B.factorial := by
    have q := Real.pow_div_factorial_le_exp L lp.le B
    rw [show exp L = x from exp_log xp] at q
    exact (div_le_iff₀ (by positivity)).mp q
  have ht : h*L^B ≤ x := by
    rw [show h = x/L^(B+2) from rfl,pow_add,div_mul_eq_mul_div]
    rw [div_le_iff₀ (by positivity),←mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  apply (mul_le_mul_of_nonneg_right u (pow_nonneg lp.le B)).trans
  have left : (‖weightedPrefix muSeq (x+h)‖ + ‖weightedPrefix muSeq x‖)/h*L^B ≤ 5*D*x := by
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add by' (bound x hx hl)) hp.le) (pow_nonneg lp.le B)).trans_eq
    change (D*(2*x)^2/L^(B+(B+2))+D*x^2/L^(B+(B+2)))/h*L^B = _
    unfold h
    rw [pow_add L B (B+2)]
    field_simp
    ring
  change (_ / h + (h+1)) * L^B ≤ _
  linarith only [left,ht,lfac]

theorem summatoryMobiusPolylog : SummatoryMobiusPolylog := by
  intro B
  obtain ⟨D,dp,b⟩ := mu_weighted (B+(B+2))
  refine ⟨(2:ℝ)^B*(5*D+1+B.factorial),by positivity,?_⟩
  intro Y y
  have yp : (1:ℝ) ≤ Y := by exact_mod_cast y
  have h := log_nonneg yp
  have conv : |∑ n ∈ Icc 1 Y, (μ n:ℝ)| = ‖∑ n ∈ Ioc 0 ⌊(Y:ℝ)⌋₊, muSeq n‖ := by
    rw [Nat.floor_natCast, show Ioc 0 Y = Icc 1 Y by ext; simp only [mem_Ioc,mem_Icc]; omega]
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simp [muSeq]
  rw [conv]
  by_cases big : 1 ≤ log Y
  · have xy : 1 < (Y:ℝ) := yp.lt_of_ne (by intro eq;rw [←eq,log_one] at big;norm_num at big)
    have bound := mu_unsmoothing B dp b xy big
    apply le_trans (b:=_ * ((2:ℝ)*log Y)^B)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (show 1+log Y ≤ 2*log Y by linarith) B) (norm_nonneg _)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℝ)^B by positivity)]
  · have aux : ‖∑ n ∈ Ioc 0 ⌊(Y:ℝ)⌋₊, muSeq n‖ ≤ Y := by
      apply (norm_sum_le _ _).trans
      apply le_trans (sum_le_sum fun n _ => muSeq_norm n)
      simp
    have sm := pow_le_pow_left₀ (by positivity : 0 ≤ 1+log Y)
      (show 1+log Y ≤ 2 by linarith) B
    apply (mul_le_mul aux sm (by positivity) (by positivity)).trans
    rw [mul_comm (Y:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α:=ℝ) B.factorial])) (by positivity)

end
end Erdos287PrimeTheory.Fusion
