import Erdos287GapTheory.CubeMarginal
import Erdos287GapTheory.ProductTransfer

namespace Erdos287GapTheory.Maynard.Cube
open Finset MeasureTheory Set AffineSieve.Transfer
open scoped Topology
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
theorem split_inner {n : ℕ} (i : Fin (n+1)) {f : V (n+1)→ℝ} (hf : Continuous f) :
    mean f=mean (fun x : V n => ∫ t in (0:ℝ)..1, f (i.insertNth t x)) := by
  let e : ℝ × V n ≃ᵐ V (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have he : e ⁻¹' Set.Icc (0:V (n+1)) 1 = Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:V n) 1 :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  unfold mean
  rw [← hem.map_eq,setIntegral_map_equiv,he,Measure.volume_eq_prod,← setIntegral_prod_swap,setIntegral_prod]
  · apply setIntegral_congr_fun measurableSet_Icc; intro x _
    dsimp only
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    rfl
  · change IntegrableOn (fun z : V n×ℝ => f (i.insertNth z.2 z.1)) _ _
    rw [← Icc_prod_eq ((0:V n),0) (1,1)]
    exact (hf.comp (continuous_snd.finInsertNth i continuous_fst)).integrableOn_Icc

/-- The extra coordinate is free, the other 400 coordinates form the
first tuple. Replacing coordinate m by that free coordinate gives the second. -/
def doubleTest (m : Fin 400) (x : V 401) :=
  testF (Fin.tail x)*testF (Function.update (Fin.tail x) m (x 0))

theorem contDiff_doubleTest (m : Fin 400) : ContDiff ℝ 1 (doubleTest m) := by
  have htail : ContDiff ℝ 1 (Fin.tail (α:=fun _ : Fin 401 => ℝ)) := contDiff_pi.mpr fun i => contDiff_apply _ _ _
  have hreplace : ContDiff ℝ 1 (fun x : V 401 => Function.update (Fin.tail x) m (x 0)) := by
    apply contDiff_pi.mpr; intro i; by_cases h : i=m
    · subst i; simpa using (show ContDiff ℝ 1 (fun x : V 401 => x 0) from contDiff_apply _ _ _)
    · simpa [Function.update_of_ne h,Fin.tail] using (show ContDiff ℝ 1 (fun x : V 401 => x i.succ) from contDiff_apply _ _ _)
  exact (contDiff_testF.comp htail).mul (contDiff_testF.comp hreplace)

theorem double_cube_J (m : Fin 400) : mean (doubleTest m) = realJ m := by
  rw [split_inner (0:Fin 401) (contDiff_doubleTest m).continuous]
  simp only [Fin.insertNth_zero,doubleTest,Fin.tail_cons,Fin.cons_zero,intervalIntegral.integral_const_mul]
  change mean (fun x : V 400 => testF x * integrate m testF x) = _
  rw [split_inner m (f:=fun x : V 400 => testF x * integrate m testF x) (contDiff_testF.continuous.mul (continuous_integrate m contDiff_testF.continuous))]
  unfold integrate realJ
  simp_rw [Fin.update_insertNth,intervalIntegral.integral_mul_const,pow_two]

end
end Erdos287GapTheory.Maynard.Cube
