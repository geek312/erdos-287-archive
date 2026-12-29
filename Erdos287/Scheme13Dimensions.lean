import Erdos287.Scheme13FarPresieve

/-! Elementary numerical margins of the far box. We keep K symbolic.
The test uses hK = 1/30160 and K/W = 14. -/
namespace Erdos287.Scheme13Dimensions
open Real Scheme12FarCDF Scheme13FarPresieve
noncomputable section

def span (K : ℕ) : ℝ := (K:ℝ)/14
def scale (K : ℕ) : ℝ := 1/(30160*(K:ℝ))

structure Shape (K : ℕ) (h W : ℝ) : Prop where
  kp : 0 < K
  ku : (K:ℝ) ≤ dy 873
  lower : 1000000 ≤ W
  relation : (K:ℝ) = 14*W
  norm : (K:ℝ)*h = 1/30160
  small : 1/dy 890 ≤ h
  cap : h*(W-1) ≤ 1
  logs : 60195/100 ≤ log W ∧ log W ≤ 60209/100

theorem span_log {W : ℝ} (hw : W = 10/7*dy 868) :
    60195/100 ≤ log W ∧ log W ≤ 60209/100 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (7:ℝ)/10)
  rw [show (7:ℝ)/10 = (10/7:ℝ)⁻¹ by norm_num,Real.log_inv] at h
  have l := Real.log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ)/7)
  rw [hw,log_mul (by norm_num) (dy_pos _).ne',dy,log_pow,Nat.cast_ofNat]
  constructor <;> linarith only [h,l,log_two_gt_d9,log_two_lt_d9]

theorem shape {K : ℕ} (hk : (K:ℝ) = 5*dy 870) : Shape K (scale K) (span K) := by
  have e : span K = 10/7*dy 868 := by
    unfold span
    rw [hk,show dy 870 = dy 2 * dy 868 from (dy_add 2 868).symm,
      show dy 2 = 4 by norm_num [dy]]
    ring
  have ku : (K:ℝ) ≤ dy 873 := by
    rw [hk,show dy 873 = dy 3 * dy 870 from (dy_add 3 870).symm]
    exact mul_le_mul_of_nonneg_right (by norm_num [dy]) (dy_pos _).le
  have k : 0 < (K:ℝ) := (mul_pos (by norm_num : (0:ℝ)<5) (dy_pos _)).trans_eq hk.symm
  have s : 0 < scale K := by unfold scale; positivity
  have n : (K:ℝ)*scale K = 1/30160 := by unfold scale; field_simp
  refine ⟨Nat.cast_pos.mp k,ku,?_,by unfold span; ring,n,?_,?_,span_log e⟩
  · rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dy_mono (by decide : 20 ≤ 868))
      (by norm_num : 0 ≤ (10:ℝ)/7))
    norm_num [dy]
  · apply one_div_le_one_div_of_le (by positivity)
    refine le_trans (mul_le_mul (show (30160:ℝ) ≤ dy 17 by norm_num [dy]) ku
      k.le (dy_pos _).le) ?_
    rw [dy_add]
  · unfold span
    linarith only [n,s]

variable {K : ℕ} {h W : ℝ}

theorem Shape.hpos (c : Shape K h W) : 0 < h := (one_div_pos.mpr (dy_pos _)).trans_le c.small
theorem Shape.wpos (c : Shape K h W) : 1 < W := by linarith only [c.lower]
theorem Shape.kpos (c : Shape K h W) : (0:ℝ) < K := Nat.cast_pos.mpr c.kp

theorem dy_tiny : 1/dy 5000 ≤ 1/1000000 :=
  one_div_le_one_div_of_le (by norm_num)
    ((show 1000000 ≤ dy 20 by norm_num [dy]).trans (dy_mono (by decide)))

theorem Shape.second_mass (c : Shape K h W) :
    999999/1000000 ≤ 1 - 1/W ∧ 1 - 1/W ≤ 1 := by
  have u := one_div_le_one_div_of_le (by norm_num) c.lower
  constructor <;> linarith only [u,one_div_pos.mpr (zero_lt_one.trans c.wpos)]

end
end Erdos287.Scheme13Dimensions
