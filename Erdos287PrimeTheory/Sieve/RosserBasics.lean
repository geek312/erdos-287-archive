import Mathlib

/-! Finite cubic Rosser weights and the initial continuous sieve profiles. -/

open Finset
open scoped Interval

namespace Erdos287PrimeTheory.ContinuousRosser

noncomputable section

/-- Primes are visited in descending order. After an odd number of choices,
the next inclusion is an even prefix, hence subject to the cubic gate.
The remaining level is divided by every selected prime. -/
def eval (g : ℕ → ℝ) : List ℕ → Bool → ℝ → ℝ
  | [], _, _ => 1
  | p :: ps, upper, D =>
    eval g ps upper D -
      if upper = false ∨ (p : ℝ) ^ 3 ≤ D then g p * eval g ps (!upper) (D / p) else 0

def euler (g : ℕ → ℝ) (ps : List ℕ) : ℝ := (ps.map (fun p => 1 - g p)).prod

/-- Buchstab's one-prime identity, including the change to the upper weights
after choosing the first prime. Iteration sums over all possible first primes. -/
theorem lower_cons (g : ℕ → ℝ) (p : ℕ) (ps : List ℕ) (D : ℝ) :
    eval g (p :: ps) false D =
      eval g ps false D - g p * eval g ps true (D / p) := by simp [eval]

/-- The finite Euler product lies between the two actual sieve polynomials. -/
theorem eval_bounds (g : ℕ → ℝ) (ps : List ℕ)
    (hg : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1) (D : ℝ) :
    eval g ps false D ≤ euler g ps ∧ euler g ps ≤ eval g ps true D := by
  induction ps generalizing D with
  | nil => simp [eval, euler]
  | cons p ps ih =>
    have gp := hg p (by simp)
    have tail (q : ℕ) (hq : q ∈ ps) := hg q (by simp [hq])
    have h := ih tail D
    have hchild := ih tail (D / p)
    have V : 0 ≤ euler g ps := by
      apply List.prod_nonneg
      simpa [List.mem_map] using fun q (hq : q ∈ ps) => sub_nonneg.mpr (tail q hq).2
    rw [show euler g (p :: ps) = (1 - g p) * euler g ps by simp [euler], lower_cons]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hchild.2 gp.1, h.1]
    · by_cases gate : (p : ℝ) ^ 3 ≤ D
      · simp only [eval, Bool.true_eq_false, false_or, if_pos gate, Bool.not_true]
        nlinarith [mul_le_mul_of_nonneg_left hchild.1 gp.1, h.2]
      · simp only [eval, Bool.true_eq_false, false_or, if_neg gate, sub_zero]
        nlinarith [mul_nonneg gp.1 V, h.2]

/-- The claimed truncated subtraction at s = 3 would say these quantities
agree, since the interval (z^(s-2),z] is empty. The rejected pair is (7,5). -/
theorem cube_endpoint_deficit :
    let g := fun p : ℕ => 1 / ((p : ℝ) - 1)
    euler g [7, 5, 3] - eval g [7, 5, 3] false (7 ^ 3) = 1 / 48 := by
  norm_num [eval, euler]

/-- An Abel summation bound for transferring a prime-box discrepancy to
any decreasing nonnegative kernel. The error is independent of the number
of points or of a mesh. Use F(j) equal to the cumulative mass of the
prime atoms minus the cumulative comparison mass on (a,j]. -/
theorem abel_kernel_discrepancy (F w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {ε : ℝ}
    (hzero : F a = 0) (hF : ∀ j ∈ Icc a b, |F j| ≤ ε)
    (hw : Antitone w) (hw0 : 0 ≤ w b) :
    |∑ j ∈ Ioc a b, (F j - F (j - 1)) * w j| ≤ ε * w a := by
  have abel (n : ℕ) (hn : a ≤ n) :
      (∑ j ∈ Ioc a n, (F j - F (j - 1)) * w j) =
        F n * w n + ∑ j ∈ Ioc a n, F (j - 1) * (w (j - 1) - w j) := by
    induction n, hn using Nat.le_induction with
    | base => simp [hzero]
    | succ k hk ih =>
      rw [sum_Ioc_succ_top (by omega), ih, sum_Ioc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel]
      ring
  have telescope (n : ℕ) (hn : a ≤ n) :
      (∑ j ∈ Ioc a n, (w (j - 1) - w j)) = w a - w n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top (by omega), ih]
      simp
  have variation : (∑ j ∈ Ioc a b, |F (j - 1) * (w (j - 1) - w j)|) ≤
      ε * (w a - w b) := by
    rw [← telescope b hab, mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ioc.mp hj
    have pos := sub_nonneg.mpr (hw (Nat.sub_le j 1))
    rw [abs_mul, abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right (hF _ (mem_Icc.mpr ⟨by omega, by omega⟩)) pos
  rw [abel b hab]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw0]
  have edge := mul_le_mul_of_nonneg_right (hF b (mem_Icc.mpr ⟨hab, le_rfl⟩)) hw0
  have interior := (Finset.abs_sum_le_sum_abs _ _).trans variation
  linarith only [edge, interior]

def upperInitial (u : ℝ) : ℝ := 2 * Real.exp Real.eulerMascheroniConstant / u

def lowerInitial (s : ℝ) : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s

/-- The initial-strip delay equation integrated from the zero boundary at 2.
Whenever 2 ≤ s ≤ 3 the integrand needs the upper profile only on [1,2]. -/
theorem integrate_upper_initial {s : ℝ} (hs : 2 ≤ s) :
    s * lowerInitial s = ∫ t in (2 : ℝ)..s, upperInitial (t - 1) := by
  have h := intervalIntegral.integral_comp_sub_right
    (a := (2 : ℝ)) (b := s) upperInitial 1
  rw [h]
  norm_num only at *
  simp only [upperInitial, div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < s - 1)]
  unfold lowerInitial
  field_simp

/-- A numerical margin for the density main terms after cancelling exp γ.
This compares real numbers; applying it to prime counts also requires the
finite density convergence, the product normalization, and the remainder. -/
theorem profile_margins {C : ℝ} (hC : 654 / 1000 ≤ C) :
    104 / 100 < 10 * C * Real.log (599 / 400) / (999 / 400) ∧
    176 / 100 < 12 * C * Real.log (97 / 50) / (147 / 50) := by
  have h5 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < ((599 / 400 : ℝ) ^ 2) / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h5
  have h6 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (97 / 100 : ℝ))
  have shift : Real.log (97 / 100) = Real.log (97 / 50) - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [shift] at h6
  norm_num at h5 h6
  have h5' : (399 / 1000 : ℝ) ≤ Real.log (599 / 400) := by linarith [Real.log_two_gt_d9]
  have h6' : (661 / 1000 : ℝ) ≤ Real.log (97 / 50) := by linarith [Real.log_two_gt_d9]
  constructor
  · nlinarith [mul_le_mul hC h5' (by norm_num) (by linarith : 0 ≤ C)]
  · nlinarith [mul_le_mul hC h6' (by norm_num) (by linarith : 0 ≤ C)]

end
end Erdos287PrimeTheory.ContinuousRosser
