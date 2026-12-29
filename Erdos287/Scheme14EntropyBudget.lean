import Erdos287.Scheme14EntropyScale
import Erdos287.Scheme14Language
import Erdos287.Scheme13PairObstruction

/-!
Finite numerical conditions for deleting the charged starts while retaining
one half of the input lower bound. No uniformity in the dimension or the
coefficient is built into the final asymptotic statement.
-/
namespace Erdos287.Scheme14Entropy
open Real Filter Asymptotics Scheme9Paths Scheme14 Scheme13PairObstruction
noncomputable section
set_option maxHeartbeats 1600000

variable {M U K : ℕ} {c : ℝ}

def overhead (K : ℕ) (c : ℝ) (M : ℕ) :=
  17 * (K:ℝ) * log (loss M) + log (1/c)

def cutoff (U K : ℕ) (c : ℝ) :=
  max (25168240 * width U) (max ((136*(K:ℝ))^2) (4*log (1/c)))

theorem budget (hu : 2 ≤ U) (h : cutoff U K c ≤ log M) :
    (3*U)^2 < M ∧ 12584120 * width U + overhead K c M ≤ log M := by
  obtain ⟨w,k,b⟩ := (show 25168240 * width U ≤ log M ∧
      (136*(K:ℝ))^2 ≤ log M ∧ 4*log (1/c) ≤ log M from by
    simpa only [cutoff,max_le_iff] using h)
  obtain ⟨lo,_,hi⟩ := width_bounds hu
  have lg : 1 ≤ log M := by linarith only [w,lo]
  have mp : 0 < (M:ℝ) := by
    by_contra! hm
    have z : (M:ℝ) = 0 := le_antisymm hm (Nat.cast_nonneg _)
    rw [z,log_zero] at lg
    linarith
  refine ⟨?_,?_⟩
  · have lt : (3*(U:ℝ))^2 < (M:ℝ) := by
      have up : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U by omega)
      rw [← log_lt_log_iff (by positivity) mp,log_pow,Nat.cast_ofNat]
      have cmp := log_le_log (by positivity : (0:ℝ)<3*U)
        (by linarith : 3*(U:ℝ) ≤ 12*U)
      linarith only [w,lo,hi,cmp]
    exact_mod_cast lt
  · have lp := zero_lt_one.trans_le lg
    have b₁ : 136*(K:ℝ) ≤ √(log M) := Real.le_sqrt_of_sq_le k
    have b₂ : log (loss M) ≤ 2*√(log M) := by
      refine (log_sqrt (loss_pos _)).trans ?_
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt lp.le]
      unfold loss
      linarith only [lg]
    have pen := mul_le_mul b₁ b₂ (log_nonneg (loss_one M)) (sqrt_nonneg _)
    unfold overhead
    linarith only [pen,Real.mul_self_sqrt lp.le,w,b]

/-- The entire charge, including primes counted more than once through
different cofactors, is within half the mass allowed by the input. -/
theorem charge_cost (hu : 2 ≤ U) (mp : 0 < M) (hc : 0 < c)
    (budget_ok : 12584120 * width U + overhead K c M ≤ log M) :
    ((charge M U).card:ℝ) * loss M^(17*K) ≤ c/2 * M := by
  let T := entropyList M (3*U)
  have mp' := (Nat.cast_pos.mpr mp : (0:ℝ) < M)
  have lp := loss_pos M
  have h : ((charge M U).card:ℝ) ≤ 2 * (T.card:ℝ) * (3*(U:ℝ)) := by
    exact_mod_cast charge_bound M U
  refine (mul_le_mul_of_nonneg_right h (pow_pos lp _).le).trans ?_
  by_cases small : T.card = 0
  · rw [small,Nat.cast_zero,mul_zero,zero_mul,zero_mul]
    positivity
  have up : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U by omega)
  have cp : 0 < (T.card:ℝ) := by positivity
  have test : (12*U:ℝ) * T.card * loss M^(17*K) ≤ c*M := by
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) cp.ne',
      log_pow,log_mul hc.ne' mp'.ne']
    push_cast
    have count : log (T.card:ℝ) ≤ 12584112 * width U := list_bound hu M
    rw [overhead,one_div,log_inv] at budget_ok
    obtain ⟨l,_,b⟩ := width_bounds hu
    linarith only [budget_ok,count,l,b]
  linarith only [test]

/-- Uniform entropy saving as the row scale grows, for each fixed K and c. -/
theorem cutoff_sublinear (K : ℕ) (c : ℝ) :
    (fun U => cutoff U K c) =o[atTop] (fun U : ℕ => (U:ℝ)) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,width_small.bound
    (show 0 < ε/25168240 by positivity),
    Scheme13EntropyTheta.mt.eventually_ge_atTop
      (max ((136*K:ℝ)^2) (4*log (1/c)) / ε)] with U hu h l
  have hp := (zero_le_one.trans (width_bounds hu).1 : 0 ≤ width U)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
    abs_of_nonneg (Nat.cast_nonneg _)] at h
  have cp : 0 ≤ cutoff U K c :=
    (mul_nonneg (by norm_num) hp).trans (le_max_left _ _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg cp,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact max_le (by linarith only [h]) (by rw [mul_comm ε]; exact (div_le_iff₀ hε).mp l)

end
end Erdos287.Scheme14Entropy
