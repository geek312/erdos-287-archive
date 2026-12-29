import verification.entropy.Scheme13IteratedScale

/-! The truncated product grows no faster than a square, even
where the number of factors changes. -/
namespace Erdos287.Scheme13ScaleRatio
open Real Scheme13IteratedScale
noncomputable section
set_option maxHeartbeats 900000
variable {v u : ℝ}

theorem first (hu : 1 ≤ u) (h : u ≤ exp 2) :
    scale u = u * max 1 (log u) := by
  rcases hu.eq_or_lt with e|e
  · subst u
    rw [small le_rfl,log_one,max_eq_left zero_le_one,one_mul]
  rw [expand e]
  by_cases hp : 1 < log u
  · have l := (log_le_iff_le_exp (by linarith : 0 < u)).mpr h
    have b := log_le_log (by linarith : 0 < log u) l
    rw [expand hp,small (show log (log u) ≤ 1 by linarith [log_two_lt_d9]),mul_one,
      max_eq_right hp.le]
  · rw [small (le_of_not_gt hp),max_eq_left (le_of_not_gt hp)]

theorem base (hv : 1 ≤ v) (h : v ≤ u) (hu : u ≤ exp 2) :
    scale u * v^2 ≤ scale v * u^2 := by
  rw [first (hv.trans h) hu,first hv (h.trans hu)]
  have vp : 0 < v := by linarith
  have up : 0 < u := by linarith
  have r := log_le_sub_one_of_pos (div_pos up vp)
  rw [log_div up.ne' vp.ne'] at r
  have e : (log u - log v + 1)*v ≤ u := (le_div_iff₀ vp).mp (by linarith)
  let z := max 1 (log v)
  have z1 : 1 ≤ z := le_max_left _ _
  have b : max 1 (log u)*v ≤ z*u := by
    rw [max_mul_of_nonneg _ _ vp.le]
    refine max_le (by linarith [le_mul_of_one_le_left up.le z1]) ?_
    have a := mul_le_mul_of_nonneg_right (show log v ≤ z from le_max_right _ _) vp.le
    linarith only [e,a,mul_le_mul_of_nonneg_right z1 (sub_nonneg.mpr h)]
  change _ ≤ v*z*u^2
  linarith only [mul_le_mul_of_nonneg_left b (mul_pos up vp).le]

theorem contraction (h : exp 2 ≤ v) (h' : v ≤ u) :
    (log u)^2 * v ≤ (log v)^2 * u := by
  have vp := (exp_pos 2).trans_le h
  have up := vp.trans_le h'
  have hv : 2 ≤ log v := (le_log_iff_exp_le vp).mpr h
  let t := (log u-log v)/2
  have tp : 0 ≤ t := by unfold t; linarith [log_le_log vp h']
  have a : log u ≤ log v * exp t := by
    have b : log u = 2*t+log v := by unfold t;ring
    linarith only [b,mul_le_mul_of_nonneg_left (add_one_le_exp t)
      (show 0 ≤ log v by linarith),mul_le_mul_of_nonneg_right hv tp]
  have e : (exp t)^2 = u/v := by
    rw [sq,← exp_add,show t+t = log u - log v by unfold t;ring,exp_sub,exp_log up,exp_log vp]
  have z := pow_le_pow_left₀ (by linarith [log_le_log vp h'] : 0 ≤ log u) a 2
  rw [mul_pow,e,← mul_div_assoc] at z
  exact (le_div_iff₀ vp).mp z

theorem quadratic (hv : 1 ≤ v) (h : v ≤ u) :
    scale u * v^2 ≤ scale v * u^2 := by
  induction u using scale.induct generalizing v with
  | case2 x hx => exact base hv h ((le_of_not_gt hx).trans (one_le_exp_iff.mpr (by norm_num)))
  | case1 x hx ih =>
    by_cases low : x ≤ exp 2
    · exact base hv h low
    have step (a : ℝ) (ha : exp 2 ≤ a) (e : a ≤ x) :
        scale x * a^2 ≤ scale a * x^2 := by
      have ap := (exp_pos _).trans_le ha
      have a1 : 1 < a := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).trans_le ha
      have l : 2 ≤ log a := (le_log_iff_exp_le ap).mpr ha
      have y := ih (by linarith : 1 ≤ log a) (log_le_log ap e)
      have c := contraction ha e
      rw [expand hx,expand a1]
      apply le_of_mul_le_mul_right _ (pow_pos (show 0 < log a by linarith) 2)
      have d := mul_le_mul_of_nonneg_right y (show 0 ≤ x*a^2 by positivity)
      have f := mul_le_mul_of_nonneg_right c (show 0 ≤ scale (log a)*x*a from
        mul_nonneg (mul_nonneg (zero_le_one.trans (ge _)) (by linarith)) ap.le)
      linarith only [d,f]
    by_cases hi : exp 2 ≤ v
    · exact step v hi h
    have y := step (exp 2) le_rfl ((lt_of_not_ge low).le)
    have a := base hv ((lt_of_not_ge hi).le) le_rfl
    apply le_of_mul_le_mul_right _ (show 0 < (exp 2)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg v),mul_le_mul_of_nonneg_right a (sq_nonneg x)]

theorem square (h : 1 ≤ u) : scale u ≤ u^2 := by
  simpa [small (le_refl (1:ℝ))] using quadratic (le_refl (1:ℝ)) h

end
end Erdos287.Scheme13ScaleRatio
