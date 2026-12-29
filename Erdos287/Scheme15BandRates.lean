import Erdos287.Scheme15BandAux
namespace Erdos287.Scheme15Band
open Real Finset Filter Scheme15Completion
noncomputable section
set_option maxHeartbeats 1600000
variable {W : ℕ} {x C : ℝ}

/-- On the short auxiliary interval, all needed cofactors are at most
the smooth cutoff, whereas the auxiliary primes exceed the cutoff. -/
theorem scale_cut (big : 2 ≤ (W:ℝ)^((1:ℝ)/110)) (wp : 1 ≤ (W:ℝ))
    (xp : 0<x) (hi : (W:ℝ) ≤ x^((11:ℝ)/10)) :
    (cut W:ℝ)<x ∧ ∀ r : ℝ, x<r → (W:ℝ)/r ≤ cut W := by
  have w := zero_lt_one.trans_le wp
  have root : (W:ℝ)^((10:ℝ)/11) ≤ x := by
    refine (Real.rpow_le_rpow w.le hi (by norm_num : (0:ℝ)≤10/11)).trans_eq ?_
    rw [← Real.rpow_mul xp.le]
    norm_num
  have two : 2*(W:ℝ)^((9:ℝ)/10) ≤ x := by
    apply le_trans _ root
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0≤(W:ℝ)^((9:ℝ)/10))).trans_eq ?_
    rw [← Real.rpow_add w]
    norm_num
  have mid : 2 ≤ (W:ℝ)^((1:ℝ)/10) :=
    big.trans (Real.rpow_le_rpow_of_exponent_le wp (by norm_num))
  have low : (W:ℝ)^((1:ℝ)/10) ≤ 2*(cut W:ℝ) := by
    have t : (W:ℝ)^((1:ℝ)/10)<(cut W:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [mid,t]
  have high : (cut W:ℝ)<x := by
    have z : (cut W:ℝ) ≤ (W:ℝ)^((1:ℝ)/10) := Nat.floor_le (by positivity)
    have v : (W:ℝ)^((1:ℝ)/10) ≤ (W:ℝ)^((9:ℝ)/10) :=
      Real.rpow_le_rpow_of_exponent_le wp (by norm_num)
    linarith only [z,mid,two,v]
  refine ⟨high,?_⟩
  intro r hr
  rw [div_le_iff₀ (xp.trans hr)]
  calc
    _ = (W:ℝ)^((1:ℝ)/10)*(W:ℝ)^((9:ℝ)/10) := by rw [← Real.rpow_add w];norm_num
    _ ≤ 2*(cut W:ℝ)*(W:ℝ)^((9:ℝ)/10) := mul_le_mul_of_nonneg_right low (by positivity)
    _ = (cut W:ℝ)*(2*(W:ℝ)^((9:ℝ)/10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (two.trans hr.le) (by positivity)

theorem scale_price (hc : 0<C) (xp : 1<x) (large : 8*C^2 ≤ log x)
    (wl : 1 ≤ log W) (hi : (W:ℝ) ≤ x^((11:ℝ)/10)) :
    2*(C/log x) ≤ κ W := by
  have lx := log_pos xp
  have w : 0 < (W:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at wl
    norm_num at wl
  have top := log_le_log w hi
  rw [Real.log_rpow (zero_lt_one.trans xp)] at top
  have bound : (log W)^((1:ℝ)/8) ≤ √(log W) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le wl (by norm_num)
  have pos := zero_lt_one.trans_le wl
  have price : 2*C*√(log W) ≤ log x := by
    apply le_of_sq_le_sq _ lx.le
    rw [mul_pow,Real.sq_sqrt pos.le]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show log W ≤ 2*log x by linarith) (sq_nonneg C),
      mul_le_mul_of_nonneg_right large lx.le]
  rw [κ,← mul_div_assoc,div_le_div_iff₀ lx (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans price

theorem small_cut (b : Base W) : cut W < W := by
  have w := b.1
  have a : 1 < (W:ℝ) := by exact_mod_cast (show 1<W by omega)
  have z : (cut W:ℝ) ≤ (W:ℝ)^((1:ℝ)/10) := Nat.floor_le (by positivity)
  have u := z.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt a
    (by norm_num : (1:ℝ)/10<1)).trans_eq (rpow_one _))
  exact_mod_cast u

end
end Erdos287.Scheme15Band
