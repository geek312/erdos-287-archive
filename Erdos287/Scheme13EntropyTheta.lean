import Erdos287.Scheme12SharpEntropy

/-! A logarithmic rate at modulus one, with uniform control on
all rounded endpoints above the square root. -/
namespace Erdos287.Scheme13EntropyTheta
open Finset Filter Real Chebyshev Erdos287GapTheory OAI.LargePrimeGaps
open scoped Topology
noncomputable section

theorem theta_squared :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      |Chebyshev.theta n - (n:ℝ)| * (log n)^2 ≤ C*n := by
  obtain ⟨C,hC,bd⟩ := endpoint_polynomial 0 2 (by norm_num) (by norm_num)
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have q : Tendsto (fun n : ℕ => log (n:ℝ)^4/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp nt
  refine ⟨C+|D|,by positivity,?_⟩
  filter_upwards [nt.eventually bd,q.eventually_lt_const zero_lt_one,
    nt.eventually_gt_atTop 1] with n hb hs hn
  have hp := log_pos hn
  have em : |Chebyshev.psi n-(n:ℝ)| ≤ C * n / (log n)^2 := by
    have hd := endpointClassError_le n (q:=1) (c:=0) (by decide) (by decide)
    have hq : (endpointError (n:ℝ) 1 : ℝ) ≤ C * n / (log n)^2 := by
      simpa [Real.rpow_neg hp.le,div_eq_mul_inv] using hb
    simpa [Chebyshev.psi,residuePrefix,residueSlice,Nat.mod_one] using hd.trans hq
  have hh : (log n)^2 ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact ((div_lt_iff₀ (zero_lt_one.trans hn)).mp hs).le.trans (by simp)
  have less : |Chebyshev.theta n - (n:ℝ)| ≤ |Chebyshev.psi n - (n:ℝ)| + |D| * √(n:ℝ) := by
    have h := (hD n).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sqrt_nonneg _))
    obtain ⟨hl,hu⟩ := abs_le.mp (le_refl |Chebyshev.psi n - (n:ℝ)|)
    exact abs_le.mpr ⟨by linarith,by linarith [Chebyshev.theta_le_psi n, mul_nonneg (abs_nonneg D) (sqrt_nonneg (n:ℝ))]⟩
  refine (mul_le_mul_of_nonneg_right less (sq_nonneg _)).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add ((le_div_iff₀ (sq_pos_of_pos hp)).mp em) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg n))) (abs_nonneg _)

theorem theta_linear : ∀ᶠ n : ℕ in atTop, |Chebyshev.theta n - (n:ℝ)| * log n ≤ n := by
  obtain ⟨C,hC,h⟩ := theta_squared
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,(tendsto_log_atTop.comp nt).eventually_ge_atTop C] with n hn hl
  change C ≤ log n at hl
  apply le_of_mul_le_mul_right _ (hC.trans_le hl)
  rw [mul_assoc,← sq]
  exact hn.trans (by rw [mul_comm C]; gcongr)


def x (M : ℕ) := log M
def y (M : ℕ) := log (x M)
def z (M : ℕ) := log (y M)
def w (M : ℕ) := log (z M)
def precision (M : ℕ) := 200 * (y M)^2

theorem mt : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem xt : Tendsto x atTop atTop := tendsto_log_atTop.comp mt
theorem yt : Tendsto y atTop atTop := tendsto_log_atTop.comp xt
theorem zt : Tendsto z atTop atTop := tendsto_log_atTop.comp yt
theorem wt : Tendsto w atTop atTop := tendsto_log_atTop.comp zt

theorem powers (n : ℕ) (c : ℝ) : ∀ᶠ u : ℝ in atTop, c * (log u)^n ≤ u := by
  have h : Tendsto (fun u : ℝ => c * ((log u)^n/u)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).const_mul c
  filter_upwards [eventually_gt_atTop 0,h.eventually_lt_const zero_lt_one] with u hu hb
  rw [← mul_div_assoc,div_lt_one hu] at hb
  exact hb.le

theorem uniform_theta : ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, (M:ℝ) ≤ ((n:ℝ)+1)^2 →
    0 < n ∧ precision M ≤ n ∧ |Chebyshev.theta n - (n:ℝ)| * precision M ≤ n := by
  obtain ⟨n₀,h⟩ := eventually_atTop.mp theta_linear
  filter_upwards [mt.eventually_gt_atTop ((((max 2 n₀:ℕ):ℝ)+1)^2),
    xt.eventually (powers 2 800)] with M hm hu
  intro n hn
  have big : max 2 n₀ < n := by
    by_contra! he
    have he' : (n:ℝ) ≤ (max 2 n₀:ℕ) := by exact_mod_cast he
    exact hm.not_ge (hn.trans (by gcongr))
  have ln : 2 ≤ (n:ℝ) := by exact_mod_cast (le_max_left _ _).trans big.le
  have ps : precision M ≤ log n := by
    have a : (n:ℝ)+1 ≤ n^2 := by nlinarith
    have b := log_le_log (show 0 < (M:ℝ) by
      exact lt_trans (by positivity : (0:ℝ)<(((max 2 n₀:ℕ):ℝ)+1)^2) hm)
      (hn.trans (pow_le_pow_left₀ (by positivity) a 2))
    rw [log_pow,log_pow,Nat.cast_ofNat] at b
    change 800 * (y M)^2 ≤ log M at hu
    unfold precision
    linarith only [b,hu]
  exact ⟨by omega,ps.trans (log_le_self (by positivity)),
    (mul_le_mul_of_nonneg_left ps (abs_nonneg _)).trans (h n (by omega))⟩


end
end Erdos287.Scheme13EntropyTheta
