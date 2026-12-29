import Erdos287.Scheme13EntropyTheta

/-! Compare the two real cutoffs. No statement about the feasibility
or completion of prescribed entries enters the calculation. -/
namespace Erdos287.Scheme13EndpointGap
open Filter Real Scheme13EntropyTheta
open scoped Topology
noncomputable section

def necessary (M : ℕ) :=
  exp (-1)*(1-(y M+z M-log (w M)-2*log (log (w M))-42)/x M)

def prescribed (M : ℕ) := exp (-1)*(1-(y M+z M+5*w M)/x M)

theorem difference (M : ℕ) :
    necessary M - prescribed M =
      exp (-1)*((5*w M + log (w M) + 2*log (log (w M)) + 42)/x M) := by
  unfold necessary prescribed
  ring

theorem gap_limit :
    Tendsto (fun M : ℕ => (necessary M - prescribed M)/(w M/x M))
      atTop (𝓝 (5*exp (-1))) := by
  have small : Tendsto (fun M : ℕ => log (w M)/w M) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp wt
  have smaller : Tendsto (fun M : ℕ => log (log (w M))/w M) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
    · filter_upwards [wt.eventually_gt_atTop 0,
        (tendsto_log_atTop.comp wt).eventually_ge_atTop 1] with M h h'
      exact div_nonneg (log_nonneg h') h.le
    · filter_upwards [wt.eventually_ge_atTop 1] with M h
      exact div_le_div_of_nonneg_right (log_le_self (log_nonneg h))
        (zero_le_one.trans h)
  have lim := (((small.const_add 5).add (smaller.const_mul 2)).add
    (wt.const_div_atTop 42)).const_mul (exp (-1))
  simp only [mul_zero,add_zero] at lim
  rw [mul_comm 5]
  apply lim.congr'
  filter_upwards [wt.eventually_gt_atTop 0,xt.eventually_gt_atTop 0] with M h u
  rw [difference]
  field_simp

end
end Erdos287.Scheme13EndpointGap
