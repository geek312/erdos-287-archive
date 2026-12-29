import verification.entropy.Scheme13AllOrders
import Erdos287.Scheme13EntropyTheta

/-!
The entropy cost depends on the cofactor scale U. Replacing U by 3U
adds at most one to the third positive logarithm, hence costs at most
a factor four in the product of iterates.
-/
namespace Erdos287.Scheme14Entropy
open Real Filter Asymptotics Scheme13IteratedScale Scheme13ScaleRatio
open Scheme9Paths Scheme13EntropyTheta
noncomputable section
set_option maxHeartbeats 1300000

variable {M U : ℕ} {u v : ℝ}

def width (U : ℕ) : ℝ := U / log U * scale (third U)

theorem ell_step {a d : ℝ} (le : a ≤ d+u) (dp : 0 ≤ d) (bd : d+1 ≤ exp 1) :
    ell a ≤ 1 + ell u := by
  have l := le_max_left (1:ℝ) u
  have r := le_max_right (1:ℝ) u
  have e : max 1 a ≤ exp 1 * max 1 u := by
    have mul := mul_le_mul_of_nonneg_right bd (zero_le_one.trans l)
    have t := le_mul_of_one_le_right dp l
    apply max_le <;> linarith
  have h := log_le_log (by positivity : (0:ℝ) < max 1 a) e
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at h
  exact h

theorem third_bound : third (3*u) ≤ 1 + third u := by
  have e : max 1 (3*u) ≤ 3 * max 1 u := by
    apply max_le <;> linarith [le_max_left (1:ℝ) u,le_max_right (1:ℝ) u]
  have h := log_le_log (by positivity : (0:ℝ) < max 1 (3*u)) e
  rw [log_mul (by norm_num) (by positivity)] at h
  have bd : log 3 + 1 ≤ exp 1 := by
    have l := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow,Nat.cast_ofNat] at l
    linarith only [l,log_two_lt_d9,exp_one_gt_d9]
  have h₁ : ell (3*u) ≤ log 3 + ell u := h
  exact ell_step (ell_step h₁ (log_nonneg (by norm_num)) bd)
    zero_le_one (by linarith [exp_one_gt_d9])

theorem product_step (h : v ≤ 1+u) : scale v ≤ 4 * scale u := by
  let b := max 1 u
  have hb : 1 ≤ b := le_max_left _ _
  have hu : u ≤ b := le_max_right _ _
  have eq : scale b = scale u := by
    rcases le_total 1 u with he|he
    · exact congrArg scale (max_eq_right he)
    · rw [show b = 1 from max_eq_left he,small le_rfl,small he]
  refine (mono (show v ≤ 2*b by linarith)).trans ?_
  have q := quadratic hb (show b ≤ 2*b by linarith)
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le hb) 2)
  rw [eq] at q
  linarith only [q]

theorem log_sqrt (h : 0 < u) : log u ≤ √u := by
  have s := sqrt_pos_of_pos h
  have e := log_le_sub_one_of_pos (show 0 < √u/2 by positivity)
  rw [log_div s.ne' (by norm_num),Real.log_sqrt h.le] at e
  linarith only [e,log_two_lt_d9]

theorem width_bounds (hu : 2 ≤ U) :
    1 ≤ width U ∧ log U ≤ width U ∧ log (12*(U:ℝ)) ≤ 5 * width U := by
  have l : (1:ℝ) < U := by exact_mod_cast (show 1 < U by omega)
  have p := zero_lt_one.trans l
  have lp := log_pos l
  have ge' : (U:ℝ)/log U ≤ width U :=
    le_mul_of_one_le_right (div_pos p lp).le (ge _)
  have a := ((one_le_div lp).mpr (log_le_self p.le)).trans ge'
  have b : log U ≤ width U :=
    ((le_div_iff₀ lp).mpr ((mul_self_le_mul_self lp.le (log_sqrt p)).trans
      (Real.mul_self_sqrt p.le).le)).trans ge'
  refine ⟨a,b,?_⟩
  have l12 := log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ) ≤ 2^4)
  rw [log_pow,Nat.cast_ofNat] at l12
  rw [log_mul (by norm_num) p.ne']
  linarith only [a,b,l12,log_two_lt_d9]

theorem list_bound (hu : 2 ≤ U) (M : ℕ) :
    log ((entropyList M (3*U)).card : ℝ) ≤ 12584112 * width U := by
  have l : (1:ℝ) < U := by exact_mod_cast (show 1 < U by omega)
  have lp := log_pos l
  have p := zero_lt_one.trans l
  have tl : 1 < 3*U := by omega
  have tlog : 1 ≤ log ((3*U:ℕ):ℝ) := by
    rw [le_log_iff_exp_le (by positivity)]
    push_cast
    linarith only [exp_one_lt_d9,l]
  refine (Scheme13AllOrders.list_bound tl tlog M).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have s := zero_le_one.trans (ge (third (3*U)))
  calc
    _ ≤ 1048676 * ((3*U)/log U) * (4*scale (third U)) := by
      have b := product_step (third_bound (u:=U))
      have c := log_le_log p (show (U:ℝ) ≤ 3*U by linarith)
      gcongr
    _ = _ := by unfold width;ring


/-- Sublinearity with the full product of iterates. -/
theorem width_small : width =o[atTop] (fun U : ℕ => (U:ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [eventually_ge_atTop 2,xt.eventually_ge_atTop 1,
    yt.eventually_ge_atTop 1,xt.eventually (powers 2 (1/c))]
    with U hu hx hy h
  change 1 ≤ log U at hx
  change 1 ≤ log (log U) at hy
  change (1/c) * (log (log U))^2 ≤ log U at h
  rw [one_div,inv_mul_le_iff₀ hc] at h
  have hp : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have s : scale (third U) ≤ c*log U := by
    rw [triple hp hx hy]
    exact (mono (log_le_self (zero_le_one.trans hy))).trans ((square hy).trans h)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (width_bounds hu).1),
    abs_of_nonneg (Nat.cast_nonneg _),width]
  have lp := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_left s (div_nonneg (Nat.cast_nonneg _) lp.le)).trans_eq ?_
  field_simp

end
end Erdos287.Scheme14Entropy
