import Erdos287.Scheme12FarCDF

/-! Initial-interval discrepancy controls the hard box test by slicing its
subgraph. The closed endpoints also retain the atom at r = 1. -/
namespace Erdos287.Scheme13Layer
open Finset MeasureTheory Real
noncomputable section

variable {f : ℝ → ℝ} {Z : ℝ} {ι : Type*}

def layer (f : ℝ → ℝ) (y t : ℝ) := if t ≤ f y then (1:ℝ) else 0

theorem unit_area {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ t in Set.Icc 0 b, if t ≤ a then (1:ℝ) else 0) = a := by
  have h : Set.Icc (0:ℝ) a ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right hb
  calc
    _ = ∫ t in Set.Icc 0 b, (Set.Icc 0 a).indicator (fun _ => (1:ℝ)) t := by
       refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
       simp only [Set.indicator, Set.mem_Icc,ht.1, true_and]
    _ = a := by
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset h,
        setIntegral_const,volume_real_Icc,sub_zero,max_eq_left ha,smul_eq_mul,mul_one]

theorem initial_slice (hz : 0 ≤ Z) (hc : ContinuousOn f (Set.Icc 0 Z))
    (hf : AntitoneOn f (Set.Icc 0 Z)) (h0 : f 0 = 1) {t : ℝ} (ht : t ≤ 1) :
    ∃ u ∈ Set.Icc 0 Z, ∀ y ∈ Set.Icc 0 Z, t ≤ f y ↔ y ≤ u := by
  let S := {y ∈ Set.Icc 0 Z | t ≤ f y}
  have h : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ h => h.1)
  obtain ⟨u,hu,m⟩ := h.exists_isMaxOn ⟨0,⟨le_rfl,hz⟩,ht.trans_eq h0.symm⟩ continuousOn_id
  exact ⟨u,hu.1,fun y hy => ⟨fun a => m (show y ∈ S from ⟨hy,a⟩),
      fun a => hu.2.trans (hf hy hu.1 a)⟩⟩

theorem layer_integrable (hm : Measurable f) (Z : ℝ) :
    Integrable (Function.uncurry (layer f))
      ((volume.restrict (Set.Icc 0 Z)).prod (volume.restrict (Set.Icc (0:ℝ) 1))) := by
  exact (integrable_const (1:ℝ)).indicator
    (measurableSet_le measurable_snd (hm.comp measurable_fst))

theorem layer_at (f : ℝ → ℝ) (a y : ℝ) :
    Integrable (fun t => a * layer f y t) (volume.restrict (Set.Icc (0:ℝ) 1)) := by
  exact ((integrable_const (1:ℝ)).indicator
    (measurableSet_le measurable_id (measurable_const (a:=f y)))).const_mul a

/-- The discrete weights need not be normalized to total mass one. -/
theorem compare (hz : 0 ≤ Z) (hc : ContinuousOn f (Set.Icc 0 Z))
    (hm : Measurable f) (hf : AntitoneOn f (Set.Icc 0 Z)) (h0 : f 0 = 1)
    (hp : ∀ y ∈ Set.Icc 0 Z, 0 ≤ f y)
    (s : Finset ι) (x w : ι → ℝ) (hs : ∀ i ∈ s, x i ∈ Set.Icc 0 Z)
    {E : ℝ} (cdf : ∀ u ∈ Set.Icc 0 Z, |(∑ i ∈ s, if x i ≤ u then w i else 0) - u| ≤ E) :
    |(∑ i ∈ s, w i * f (x i)) - ∫ y in Set.Icc 0 Z, f y| ≤ E := by
  let a := fun t => ∑ i ∈ s, w i * layer f (x i) t
  let b := fun t => ∫ y in Set.Icc 0 Z, layer f y t
  have ia : Integrable a (volume.restrict (Set.Icc 0 1)) :=
    integrable_finsetSum _ fun i _ => layer_at f (w i) (x i)
  have ib : Integrable b (volume.restrict (Set.Icc 0 1)) :=
    (layer_integrable hm Z).integral_prod_right
  have area (y : ℝ) (hy : y ∈ Set.Icc 0 Z) :
      (∫ t in Set.Icc 0 1, layer f y t) = f y :=
    unit_area (hp y hy) ((hf ⟨le_rfl,hz⟩ hy hy.1).trans_eq h0)
  have ha : (∫ t in Set.Icc 0 1, a t) = ∑ i ∈ s, w i * f (x i) := by
    unfold a
    rw [integral_finsetSum _ (fun i _ => layer_at f (w i) (x i))]
    refine sum_congr rfl fun i hi => ?_
    rw [integral_const_mul,area _ (hs i hi)]
  have hb : (∫ t in Set.Icc 0 1, b t) = ∫ y in Set.Icc 0 Z, f y := by
    unfold b
    rw [← integral_integral_swap (layer_integrable hm Z)]
    exact setIntegral_congr_fun measurableSet_Icc area
  rw [← ha,← hb,← integral_sub ia ib,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have bd : (∫ t in Set.Icc 0 1, ‖a t - b t‖) ≤ ∫ _t in Set.Icc (0:ℝ) 1, E := by
    refine setIntegral_mono_on (ia.sub ib).norm (integrable_const _) measurableSet_Icc ?_
    intro t ht
    obtain ⟨u,hu,he⟩ := initial_slice hz hc hf h0 ht.2
    have eb : b t = u := by
      refine Eq.trans ?_ (unit_area hu.1 hu.2)
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      simp only [layer,he y hy]
    have ea : a t = ∑ i ∈ s, if x i ≤ u then w i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp [layer,he _ (hs i hi),mul_ite]
    simp only [ea,eb,Real.norm_eq_abs]
    exact cdf u hu
  simpa only [setIntegral_const,volume_real_Icc,sub_zero,max_eq_left zero_le_one,
    smul_eq_mul,one_mul] using bd

end
end Erdos287.Scheme13Layer
