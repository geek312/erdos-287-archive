import Mathlib

/-! The finite product of the successive logarithms larger than one,
starting at its argument. The number of factors is allowed to grow. -/
namespace Erdos287.Scheme13IteratedScale
open Real
noncomputable section
set_option maxHeartbeats 650000
variable {u v t : ℝ}

def ell (x : ℝ) := log (max 1 x)
def third (t : ℝ) := ell (ell (ell t))

theorem ell_nonneg (x : ℝ) : 0 ≤ ell x := log_nonneg (le_max_left _ _)
theorem ell_mono : Monotone ell := fun a b h =>
  log_le_log (by positivity) (max_le_max le_rfl h)
theorem third_mono : Monotone third := fun _ _ h => ell_mono (ell_mono (ell_mono h))
theorem uncapped (h : 1 ≤ v) : ell v = log v := by rw [ell,max_eq_right h]
theorem triple (h : 1 ≤ t) (a : 1 ≤ log t) (b : 1 ≤ log (log t)) :
    third t = log (log (log t)) := by rw [third,uncapped h,uncapped a,uncapped b]
theorem shrink (h : 1 < v) : ⌈log v⌉₊ < ⌈v⌉₊ := by
  have e : 1 ≤ ⌈v⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have d : ⌈log v⌉₊ ≤ ⌈v⌉₊ - 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub e,Nat.cast_one]
    linarith [Nat.le_ceil v,log_le_sub_one_of_pos (by linarith : 0 < v)]
  omega

def scale (v : ℝ) : ℝ := if _h : 1 < v then v * scale (log v) else 1
termination_by ⌈v⌉₊
decreasing_by exact shrink _h

theorem small (h : v ≤ 1) : scale v = 1 := by rw [scale,dif_neg (not_lt.mpr h)]
theorem expand (h : 1 < v) : scale v = v * scale (log v) := by rw [scale,dif_pos h]

theorem ge (v : ℝ) : 1 ≤ scale v := by
  induction v using scale.induct with
  | case1 x h ih => rw [expand h]; exact one_le_mul_of_one_le_of_one_le h.le ih
  | case2 x h => rw [small (le_of_not_gt h)]

theorem mono : Monotone scale := by
  intro u v h
  induction v using scale.induct generalizing u with
  | case1 x hx ih =>
    by_cases hp : 1 < u
    · rw [expand hp,expand hx]
      have p : 0 < u := by linarith
      exact mul_le_mul h (ih (log_le_log p h)) (zero_le_one.trans (ge _)) (by linarith)
    · rw [small (le_of_not_gt hp)]
      exact ge _
  | case2 x hx => rw [small (h.trans (le_of_not_gt hx)),small (le_of_not_gt hx)]

theorem dominates (v : ℝ) : v ≤ scale v := by
  by_cases h : 1 < v
  · rw [expand h]
    exact le_mul_of_one_le_right (by linarith) (ge _)
  exact (le_of_not_gt h).trans (ge _)

def gain (v : ℝ) := 1 - 1 / max 2 v
def budget (v : ℝ) := scale v * gain v

theorem gain_half (v : ℝ) : 1/2 ≤ gain v := by
  unfold gain
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (le_max_left 2 v)]

theorem gain_mono : Monotone gain := by
  intro a b h
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl h)) _

theorem budget_half (v : ℝ) : 1/2 ≤ budget v := by
  rw [budget]
  exact (gain_half v).trans (le_mul_of_one_le_left (by linarith [gain_half v]) (ge v))

theorem budget_mono : Monotone budget := by
  intro a b h
  exact mul_le_mul (mono h) (gain_mono h) (by linarith [gain_half a]) (zero_le_one.trans (ge b))

end
end Erdos287.Scheme13IteratedScale
