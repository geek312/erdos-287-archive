import Erdos287.Scheme9GRHIsolatedScales

/-! A finite threshold for one weighted progression error. The coefficient
variation is an explicit input, as are the progression estimates. -/
namespace Erdos287.Scheme10Budget
open Finset Scheme9Isolation

theorem log_cost {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * (2 * Real.log x)^2 * x^(49/100:ℝ) ≤
    640000 * x^(199/200:ℝ) := by
  have xp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xp (1/400:ℝ))
  rw [Real.log_rpow xp] at h
  have hl : 2 * Real.log x ≤ 800 * x^(1/400:ℝ) := by linarith
  have hn := Real.log_nonneg hx
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
      (Real.sqrt_nonneg x)) (by positivity)) ?_
  rw [Real.sqrt_eq_rpow, mul_pow, ← Real.rpow_mul_natCast xp.le]
  calc
    _ = 640000 * (x^(1/2:ℝ) * x^((1/400:ℝ) * (2:ℕ)) * x^(49/100:ℝ)) := by ring
    _ = 640000 * x^(199/200:ℝ) := by rw [← Real.rpow_add xp, ← Real.rpow_add xp]; norm_num
  exact le_rfl

theorem weighted_budget {C ε : ℝ} {X n : ℕ}
    (h : GRHPrimeDiscrepancyBound C X) (hn : X ≤ n) (h1 : 1 ≤ n)
    (T : Finset ℕ) (a : ℕ → ℕ) (w : ℕ → ℝ)
    (ha : ∀ q ∈ T, 1 ≤ q ∧ a q < q ∧ (a q).Coprime q)
    (hq : ∀ q ∈ T, q ≤ n) (hw : ∑ q ∈ T, |w q| ≤ (n:ℝ)^(49/100:ℝ))
    (hs : 640000*C ≤ ε * (n:ℝ)^(1/200:ℝ)) :
    |∑ q ∈ T, w q * ((∑ k ∈ (Icc 1 n).filter (fun k => k % q = a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient)| ≤ ε * n := by
  have hc := h.1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast h1
  have hp : (0:ℝ) < n := by linarith
  refine (grh_weighted_transfer h hn T a w ha).trans ?_
  calc
    _ ≤ (∑ q ∈ T, |w q|) * (C * Real.sqrt n * (2 * Real.log n)^2) := by
      rw [sum_mul]
      refine sum_le_sum fun q hqt => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity)) (abs_nonneg _)
      · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast (ha q hqt).1) hn')
      · have hq1 : (0:ℝ) < q := by exact_mod_cast (ha q hqt).1
        rw [Real.log_mul hq1.ne' hp.ne', two_mul]
        exact add_le_add_left (Real.log_le_log hq1 (by exact_mod_cast hq q hqt)) _
    _ ≤ (n:ℝ)^(49/100:ℝ) * (C * Real.sqrt n * (2 * Real.log n)^2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = C * (Real.sqrt n * (2 * Real.log n)^2 * (n:ℝ)^(49/100:ℝ)) := by ring
    _ ≤ C * (640000 * (n:ℝ)^(199/200:ℝ)) :=
      mul_le_mul_of_nonneg_left (log_cost hn') hc.le
    _ = (640000*C) * (n:ℝ)^(199/200:ℝ) := by ring
    _ ≤ ε * (n:ℝ)^(1/200:ℝ) * (n:ℝ)^(199/200:ℝ) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; norm_num

theorem sample_budget {x : ℝ} (hx : (2:ℝ)^8000 ≤ x) :
    640000 * (1:ℝ) ≤ (1/1000000:ℝ)*x^(1/200:ℝ) := by
  have h := Real.rpow_le_rpow (by positivity) hx (show (0:ℝ) ≤ 1/200 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [show ((8000:ℕ):ℝ)*(1/200)=((40:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  linarith only [h]

end Erdos287.Scheme10Budget
