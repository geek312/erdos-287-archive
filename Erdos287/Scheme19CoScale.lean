import Erdos287.Scheme19CoFamilies
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


/-- Both parameters are independent of the row prime and lower endpoint. -/
def coLimit (A : ℝ) (M : ℕ) := ⌊(log M)^A⌋₊
def coRadius (A : ℝ) (M : ℕ) := ⌊log M / (6*A*log (log M))⌋₊
def outsideRows (A : ℝ) (M : ℕ) := coExceptions M (coLimit A M) (coRadius A M)

variable {A ε : ℝ}

theorem co_explicit_exponent {x : ℝ} {B r : ℕ} (a : 1 ≤ A) (ep : 0 < ε)
    (u : 1 ≤ x) (l : 12 ≤ log x) (e : 1 ≤ ε * log x)
    (s : log x ≤ ε / (8*A) * x)
    (b : (B:ℝ) ≤ x^A) (h : (r:ℝ) ≤ x/(6*A*log x)) :
    12*(B:ℝ)^3*((B:ℝ)+1)^r ≤ exp ((1/6+ε)*x) := by
  have ap : 0 < A := by linarith
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have bp : 1 ≤ x^A := one_le_rpow u ap.le
  have h₁ : 8*A*log x ≤ ε*x := by
    rw [div_mul_eq_mul_div] at s
    linarith [(le_div_iff₀ (by positivity : 0 < 8*A)).mp s]
  have h₂ := (le_div_iff₀ (by positivity : 0 < 6*A*log x)).mp h
  have h₃ : (r:ℝ) ≤ ε*x/2 := by
    have y := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) r)
    have z := mul_le_mul_of_nonneg_right a
      (show 0 ≤ (r:ℝ)*log x by positivity)
    linarith [mul_le_mul_of_nonneg_left z ep.le,mul_le_mul_of_nonneg_left h₂ ep.le]
  have h₄ : log (2*x^A) ≤ 1 + A*log x := by
    rw [log_mul (by norm_num) (by positivity),log_rpow xp]
    linarith [log_two_lt_d9]
  calc
    _ ≤ 12*(x^A)^3*(2*x^A)^r :=
      mul_le_mul (by gcongr) (pow_le_pow_left₀ (by positivity) (by linarith) r)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←log_le_log_iff (by positivity) (by positivity),log_exp,
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_rpow xp]
      norm_num
      linarith [log_le_self (by norm_num : (0:ℝ) ≤ 12),
        mul_le_mul_of_nonneg_right a lp.le,
        mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) r)]

theorem co_exception_power (a : 1 ≤ A) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ((outsideRows A M).card:ℝ) ≤ (M:ℝ)^(1/6+ε) := by
  have ap : 0 < A := by linarith
  have t : Tendsto (fun M : ℕ => log M) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have v := tendsto_log_atTop.comp t
  filter_upwards [eventually_gt_atTop 1,t.eventually (eventually_ge_atTop 1),
    v.eventually (eventually_ge_atTop 12),v.eventually (eventually_ge_atTop (1/ε)),
    t.eventually (isLittleO_log_id_atTop.bound (by positivity : 0 < ε/(8*A)))]
    with M m u l e s
  change 1 ≤ log M at u
  change 12 ≤ log (log M) at l
  change 1/ε ≤ log (log M) at e
  have p : 0 < log M := by linarith
  have q : 0 < log (log M) := by linarith
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos p,abs_of_pos q] at s
  have ee : 1 ≤ ε * log (log M) := (div_le_iff₀' ep).mp e
  have x := co_explicit_exponent (B:=coLimit A M) (r:=coRadius A M) a ep u l ee s
    (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
  rw [Real.rpow_def_of_pos (by positivity : 0 < (M:ℝ)),mul_comm (log M)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) u).trans
    ((co_exception_count (by omega : 0 < M) _ _).trans x)

theorem co_exception_quarter (a : 1 ≤ A) :
    ∀ᶠ M : ℕ in atTop, ((outsideRows A M).card:ℝ) ≤ (M:ℝ)^((1:ℝ)/4) := by
  convert co_exception_power a (by norm_num : (0:ℝ)<1/12) using 1
  norm_num

end
end Erdos287.Scheme19Row
