import Erdos287PrimeTheory.Scheme17CoprimeWeight

/-! Split the convolution at d = Y². The quotient U/d has logarithm
at least log Y on the first part. The other part uses the half moment. -/
namespace Erdos287PrimeTheory.Fusion.CoprimeLocal
open Finset Real Filter
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1200000

private theorem quotient {Y : ℝ} (hy : 2 ≤ Y) {d U : ℕ}
    (hd : 0 < d) (up : √d ≤ Y) (hu : Y^4 < (U:ℝ)+1) :
    Y ≤ ((U/d:ℕ):ℝ) := by
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have db := (sqrt_le_iff.mp up).2
  have z : (U:ℝ) < (d:ℝ)*(((U/d:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ U hd
  by_contra! notle
  have a := mul_le_mul db (add_le_add_left notle.le 1) (by positivity) (sq_nonneg Y)
  have b : Y^2*(Y+1)+1 ≤ Y^4 := by
    have r : 1 ≤ Y^2 := one_le_pow₀ (by linarith)
    have w : Y+2 ≤ Y^2 := by nlinarith
    linarith only [r,mul_le_mul_of_nonneg_left w (sq_nonneg Y)]
  linarith only [a,b,z,hu]

private theorem trivial_muOver {X : ℕ} :
    |muOver X| ≤ 1+log X := by
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (unit_harmonic X))
  apply sum_le_sum
  intro n _
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)) (Nat.cast_nonneg _)

theorem split_bound {X t : ℕ} {Y : ℝ} {B : ℕ}
    (xp : 1 ≤ X) (tp : 0 < t) (hy : 2 ≤ Y) (hu : Y^4 < (X:ℝ)+1)
    (short : ∀ J : ℕ, Y ≤ (J:ℝ) → |muOver J| * log J^B ≤ 1) :
    |coprimeMain X t| ≤ (1+log X)/(log Y)^B +
       (1+log X)^3*((2*t).divisors.card:ℝ)/Y := by
  have yp : 0 < Y := by linarith
  have lp : 0 < log Y := log_pos (by linarith)
  have k := log_nonneg (by exact_mod_cast xp : 1 ≤ (X:ℝ))
  rw [coprime_split]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ d ∈ Icc 1 X, ((1:ℝ)/d*(1/(log Y)^B) +
        |kernel t d|/d*√d*((1+log X)/Y)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨lo,hi⟩ := mem_Icc.mp hd
      have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr lo
      rw [abs_mul,abs_div,abs_of_pos dp]
      by_cases h : √d ≤ Y
      · have q := quotient hy lo h hu
        have a := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ lp.le (log_le_log yp q) B) (abs_nonneg (muOver (X/d)))
        have r := (le_div_iff₀ (pow_pos lp B)).mpr (a.trans (short _ q))
        exact le_add_of_le_of_nonneg (mul_le_mul
          (div_le_div_of_nonneg_right (pointwise t d lo) dp.le) r (abs_nonneg _) (by positivity))
          (by positivity)
      have j : 1 ≤ X/d := (Nat.le_div_iff_mul_le lo).mpr (by simpa)
      have u := (trivial_muOver (X:=X/d)).trans (add_le_add le_rfl
        (log_le_log (Nat.cast_pos.mpr j) (Nat.cast_le.mpr (Nat.div_le_self X d))))
      apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (u.trans ?_) (by positivity)
      rw [← mul_div_assoc,le_div_iff₀ yp,mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul]
      refine add_le_add ?_ ?_
      · rw [mul_one_div]
        exact div_le_div_of_nonneg_right (unit_harmonic X) (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right (half_moment t X tp)
        (by positivity : 0 ≤ (1+log X)/Y)) (le_of_eq (by ring))

end
end Erdos287PrimeTheory.Fusion.CoprimeLocal
