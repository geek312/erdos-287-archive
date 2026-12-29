import verification.entropy.Scheme13AllEnvelopes
import Erdos287.Scheme13EndpointGap

/-! Size of the gain over the previous cutoff, on its own scale. -/
namespace Erdos287.Scheme13GainSeries
open Real Filter Scheme13EntropyTheta Scheme13EndpointGap Scheme13IteratedScale
open Scheme13ScaleRatio Scheme13AllEnvelopes
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def sixth (M : ℕ) := log (log (w M))
def refined (M : ℕ) := exp (-1)*(1-mainTerm M/x M)

theorem sixth_limit : Tendsto sixth atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp wt)

theorem log_small : Tendsto (fun v : ℝ => log (scale v)/v) atTop (𝓝 0) := by
  have z : Tendsto (fun v : ℝ => log v/v) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have y := z.const_mul 2
  simp only [mul_zero] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with u h
    exact div_nonneg (log_nonneg (ge u)) (zero_le_one.trans h)
  · filter_upwards [eventually_ge_atTop 1] with u h
    have e := log_le_log (zero_lt_one.trans_le (ge u)) (square h)
    rw [log_pow,Nat.cast_ofNat] at e
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right e (zero_le_one.trans h)

theorem saving :
    Tendsto (fun M : ℕ => (necessary M-refined M)/(sixth M/x M)) atTop (𝓝 (exp (-1))) := by
  have lim := ((log_small.comp sixth_limit).const_sub 1).const_mul (exp (-1))
  simp only [sub_zero,mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [xt.eventually_gt_atTop 0,wt.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp wt).eventually_gt_atTop 1,sixth_limit.eventually_gt_atTop 0]
    with M xp a b t
  change 1 < log (w M) at b
  have e : log (scale (w M)) = log (w M)+sixth M+log (scale (sixth M)) := by
    rw [expand a,expand b,log_mul (by linarith : w M ≠ 0)
      (mul_ne_zero (by linarith) (zero_lt_one.trans_le (ge _)).ne'),
      log_mul (by linarith : log (w M) ≠ 0) (zero_lt_one.trans_le (ge _)).ne']
    unfold sixth
    ring
  unfold necessary refined mainTerm
  rw [e]
  change exp (-1)*(1-log (scale (sixth M))/sixth M) = _
  rw [show log (log (w M)) = sixth M from rfl]
  field_simp
  ring

theorem difference :
    Tendsto (fun M : ℕ => (refined M-prescribed M)/(w M/x M))
      atTop (𝓝 (5*exp (-1))) := by
  have z := (((log_small.comp wt).const_add 5).add (wt.const_div_atTop 42)).const_mul (exp (-1))
  simp only [add_zero] at z
  rw [mul_comm 5]
  refine z.congr' ?_
  filter_upwards [xt.eventually_gt_atTop 0,wt.eventually_gt_atTop 0] with M xp wp
  unfold refined prescribed mainTerm
  change exp (-1)*(5+log (scale (w M))/w M + 42/w M) = _
  field_simp
  ring

theorem full_series (M n : ℕ) (h : ⌈w M⌉₊ ≤ n) :
    mainTerm M = y M + z M - (∑ i ∈ Finset.range n, ell^[i+1] (w M)) - 42 := by
  rw [mainTerm, Scheme13AllOrders.log_scale h]

end
end Erdos287.Scheme13GainSeries
