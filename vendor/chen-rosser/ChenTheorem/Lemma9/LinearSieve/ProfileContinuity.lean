import ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds

open Set Filter MeasureTheory
open scoped Topology

namespace Chen.LinearSieve

theorem upperLinearSieveFunction_le_five (s : ℝ) (hs : 3 / 2 ≤ s) :
    upperLinearSieveFunction s ≤ 5 := by
  have h := (upperContinuousError_bounds s (by linarith)).2
  have hm : 3 / 2 ≤ min s 2 := le_min hs (by norm_num)
  have hp : 0 < min s 2 - 1 := by linarith
  have hdiv : 2 / (min s 2 - 1) ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
  unfold upperLinearSieveFunction
  linarith

theorem continuousAt_weightedSieveIntegral_half :
    ContinuousAt (fun a : ℝ => ∫ α : ℝ in (1 / 10)..(1 / 3),
      upperLinearSieveFunction (10 * a - 10 * α) / α) (1 / 2) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 (1 / 2 : ℝ)) (μ := volume.restrict (Ioc (1 / 10 : ℝ) (1 / 3)))
    (F := fun a α : ℝ => upperLinearSieveFunction (10 * a - 10 * α) / α)
    (f := fun α : ℝ => upperLinearSieveFunction (10 * (1 / 2) - 10 * α) / α)
    (fun _ => (50 : ℝ)) ?_ ?_ (integrable_const 50) ?_
  · simpa only [ContinuousAt, intervalIntegral.integral_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)] using h
  · filter_upwards [Ioi_mem_nhds (by norm_num : (29 / 60 : ℝ) < 1 / 2)] with a ha
    change 29 / 60 < a at ha
    have hc : ContinuousOn (fun α : ℝ => upperLinearSieveFunction (10 * a - 10 * α) / α)
        (Ioc (1 / 10) (1 / 3)) := by
      apply (continuousOn_upperLinearSieveFunction.comp
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        (fun α hα => by change 1 < 10 * a - 10 * α; linarith [hα.2])).div continuousOn_id
      intro α hα
      change α ≠ 0
      linarith [hα.1]
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Ioi_mem_nhds (by norm_num : (29 / 60 : ℝ) < 1 / 2)] with a ha
    change 29 / 60 < a at ha
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with α hα
    have hs : 3 / 2 ≤ 10 * a - 10 * α := by linarith [hα.2]
    have hF := upperLinearSieveFunction_le_five _ hs
    have hF0 := upperLinearSieveFunction_ge_one (10 * a - 10 * α) (by linarith)
    have hα0 : 0 < α := by linarith [hα.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hα0.le)]
    apply (div_le_iff₀ hα0).mpr
    linarith [hα.1]
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with α hα
    have hc : ContinuousAt upperLinearSieveFunction (10 * (1 / 2) - 10 * α) :=
      continuousOn_upperLinearSieveFunction.continuousAt
        (Ioi_mem_nhds (by linarith [hα.2]))
    exact (ContinuousAt.comp' (f := fun a : ℝ => 10 * a - 10 * α) (x := (1 / 2 : ℝ)) hc
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)).div_const α


end Chen.LinearSieve
