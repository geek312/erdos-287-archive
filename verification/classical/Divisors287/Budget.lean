import Divisors287.Edge

/-! Converting weighted lower bounds to a count. Every inequality here
is uniform in the scale. The constants can be extremely small. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def order (k : ℕ) := 2*k + 15*k
def loss (x : ℝ) := 1 + Real.log x
def gain (k : ℕ) (C η : ℝ) := η^2 / (2 * 10^8 * k^2 * C * loss C ^ order k)

theorem loss_one {x : ℝ} (h : 1 ≤ x) : 1 ≤ loss x := le_add_of_nonneg_right (Real.log_nonneg h)

theorem loss_pos {x : ℝ} (h : 1 ≤ x) : 0 < loss x := one_pos.trans_le (loss_one h)

theorem loss_mul {C x : ℝ} (hC : 1 ≤ C) (hx : 1 ≤ x) :
    loss (C*x) ≤ loss C * loss x := by
  unfold loss
  rw [Real.log_mul (by linarith : C ≠ 0) (by linarith : x ≠ 0)]
  linarith only [mul_nonneg (Real.log_nonneg hC) (Real.log_nonneg hx)]

theorem gain_pos {k : ℕ} {C η : ℝ} (hk : 0 < k) (hC : 1 ≤ C) (hη : 0 < η) :
    0 < gain k C η := by
  unfold gain
  have := loss_pos hC
  positivity

theorem estimate {k : ℕ} {C η Z V x : ℝ} {U J : ℕ}
    (hk : 0 < k) (hC : 1 ≤ C) (hx : 1 ≤ x) (hη : 0 < η)
    (hZ : η*x ≤ Z * loss (C*x)^k)
    (hV : V ≤ 2 * (C*x) * loss (C*x) ^ (15*k))
    (hQ : Z^2 ≤ 10^8 * U * V)
    (hJ : U ≤ k^2 * J) :
    gain k C η * x ≤ J * loss x ^ order k := by
  have hp := loss_pos hC
  have hcx : 1 ≤ C*x := one_le_mul_of_one_le_of_one_le hC hx
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hC' : 0 < C := one_pos.trans_le hC
  have hx' : 0 < x := one_pos.trans_le hx
  have hJ' : (U:ℝ) ≤ (k:ℝ)^2 * J := by exact_mod_cast hJ
  have hV' := hQ.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  have h := hV'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ' (by norm_num : (0:ℝ) ≤ 10^8))
    (by have := loss_pos hcx; positivity))
  unfold gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hx'
  calc
    _ = (η*x)^2 := by ring
    _ ≤ (Z * loss (C*x)^k)^2 := pow_le_pow_left₀ (by positivity) hZ _
    _ = Z^2 * (loss (C*x)^k)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 2 * 10^8 * (k:ℝ)^2 * C * J * x * loss (C*x)^(order k) := by
      rw [order,pow_add, Nat.mul_comm 2 k,pow_mul]
      ring
    _ ≤ 2 * 10^8 * (k:ℝ)^2 * C * J * x * (loss C * loss x)^(order k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (loss_pos hcx).le (loss_mul hC hx) _)
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

end
end Erdos287.Denominator
