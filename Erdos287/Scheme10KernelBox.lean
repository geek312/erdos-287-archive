import Mathlib

/-!
The one-dimensional product test. We restrict the measure to the box
instead of extending the integrands by zero. The fifth-order remainder in
the real exponential suffices to obtain the constant 3/5.
-/
noncomputable section
open Set MeasureTheory
namespace Erdos287.Scheme10.KernelBox

def g (y : ℝ) := 1/(1+y)

theorem g_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ g y := by
  unfold g
  positivity

theorem g_cont {W : ℝ} : ContinuousOn g (Set.Icc 0 (W-1)) := by
  unfold g
  refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
  intro y hy
  change 1 + y ≠ (0:ℝ)
  have := hy.1
  linarith

variable {W : ℝ}

theorem box_first (hW : 1 < W) :
    (∫ y in Set.Icc 0 (W-1), g y) = Real.log W := by
  have hp : 0 ≤ W-1 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Real.log (1+y))]
  · simp [show 1+(W-1) = W by ring]
  · rw [uIcc_of_le hp]
    intro y hy
    exact ((hasDerivAt_id' y).const_add 1).log (by dsimp; linarith [hy.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp]
    exact g_cont

theorem box_second (hW : 1 < W) :
    (∫ y in Set.Icc 0 (W-1), (g y)^2) = 1-1/W := by
  have hp : 0 ≤ W-1 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -1/(1+y))]
  · rw [show 1+(W-1) = W by ring]
    ring
  · rw [uIcc_of_le hp]
    intro y hy
    have hd := (hasDerivAt_const y (-1:ℝ)).div ((hasDerivAt_id' y).const_add 1)
      (by dsimp; linarith [hy.1])
    simpa [g, Pi.div_def, div_pow] using hd
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp]
    exact g_cont.pow 2

theorem box_mean (hW : 1 < W) :
    (∫ y in Set.Icc 0 (W-1), y*(g y)^2) = Real.log W - (1-1/W) := by
  have h2 : Integrable (fun y => g y ^ 2) (volume.restrict (Icc 0 (W-1))) :=
    (g_cont.pow 2).integrableOn_Icc
  rw [← box_first hW, ← box_second hW,
    ← integral_sub (g_cont (W := W)).integrableOn_Icc h2]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro y hy
  change y*g y^2 = g y - g y^2
  have h : 0 < 1+y := by linarith [hy.1]
  unfold g
  field_simp
  ring

/-- Bound the normalized powers in the exponential series by integrating
a monomial of degree two less. -/
theorem box_power (hW : 1 < W) (k : ℕ) :
    (∫ y in Set.Icc 0 (W-1), (y/W)^(k+2)*(g y)^2) ≤
      (1-1/W)/W/((k:ℝ)+1) := by
  have hp : 0 < W := by linarith
  have hw : 0 ≤ W-1 := by linarith
  calc
    _ ≤ ∫ y in Set.Icc 0 (W-1), y^k/W^(k+2) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
      · exact (((continuousOn_id.div_const W).pow (k+2)).mul
          (g_cont.pow 2)).integrableOn_Icc
      · exact ((continuousOn_id.pow k).div_const (W^(k+2))).integrableOn_Icc
      intro y hy
      have hy0 : 0 ≤ y := hy.1
      have h1 : 0 < 1+y := by linarith
      rw [div_pow, pow_add y, g, div_pow]
      have hsq : y^2 ≤ (1+y)^2 := by nlinarith
      field_simp
      exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hy0 k)
    _ = (W-1)^(k+1) / ((k:ℝ)+1) / W^(k+2) := by
      rw [integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw,
        integral_pow, zero_pow (by omega : k+1 ≠ 0), sub_zero]
    _ ≤ W^k*(W-1) / ((k:ℝ)+1) / W^(k+2) := by
      rw [pow_succ (W-1)]
      gcongr
      linarith
    _ = _ := by
      rw [pow_add W]
      field_simp

private theorem exp_poly {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    Real.exp x ≤ 1+x+x^2/2+x^3/6+x^4/24+x^5/100 := by
  have h := Real.exp_bound' hx hu (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The fifth-order remainder contributes only 1/400 after integration. -/
theorem box_mgf (hW : 1 < W) :
    (∫ y in Set.Icc 0 (W-1), Real.exp (y/W)*(g y)^2) ≤
      (1-1/W) * Real.exp ((Real.log W/(1-1/W)-1+3/5)/W) := by
  have hp : 0 < W := by linarith
  have hq : 0 < 1-1/W := sub_pos.mpr ((div_lt_one hp).mpr hW)
  have hg : Integrable (fun y => (g y)^2) (volume.restrict (Icc 0 (W-1))) :=
    (g_cont.pow 2).integrableOn_Icc
  have hy : Integrable (fun y => y*(g y)^2/W) (volume.restrict (Icc 0 (W-1))) :=
    ((continuousOn_id.mul (g_cont.pow 2)).div_const W).integrableOn_Icc
  have ht (k : ℕ) (c : ℝ) :
      Integrable (fun y => (y/W)^k*(g y)^2/c) (volume.restrict (Icc 0 (W-1))) :=
    ((((continuousOn_id.div_const W).pow k).mul (g_cont.pow 2)).div_const c).integrableOn_Icc
  calc
    _ ≤ ∫ y in Icc 0 (W-1), (g y)^2 + y*(g y)^2/W +
        (y/W)^2*(g y)^2/2 + (y/W)^3*(g y)^2/6 +
        (y/W)^4*(g y)^2/24 + (y/W)^5*(g y)^2/100 := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
      · exact ((show ContinuousOn (fun y : ℝ => Real.exp (y/W)) (Icc 0 (W-1)) by fun_prop).mul
          (g_cont.pow 2)).integrableOn_Icc
      · exact ((((hg.fun_add hy).fun_add (ht 2 2)).fun_add (ht 3 6)).fun_add (ht 4 24)).fun_add (ht 5 100)
      intro y h
      have hx := exp_poly (div_nonneg h.1 hp.le) ((div_le_one hp).mpr (by linarith [h.2]))
      apply (mul_le_mul_of_nonneg_right hx (sq_nonneg (g y))).trans
      exact le_of_eq (by ring)
    _ ≤ (1-1/W) + (Real.log W - (1-1/W))/W + (3/5)*((1-1/W)/W) := by
      rw [integral_add ((((hg.fun_add hy).fun_add (ht 2 2)).fun_add (ht 3 6)).fun_add (ht 4 24)) (ht 5 100),
        integral_add (((hg.fun_add hy).fun_add (ht 2 2)).fun_add (ht 3 6)) (ht 4 24),
        integral_add ((hg.fun_add hy).fun_add (ht 2 2)) (ht 3 6),
        integral_add (hg.fun_add hy) (ht 2 2), integral_add hg hy,
        box_second hW, integral_div, box_mean hW,
        integral_div 2, integral_div 6, integral_div 24, integral_div 100]
      have h2 := box_power hW 0
      have h3 := box_power hW 1
      have h4 := box_power hW 2
      have h5 := box_power hW 3
      norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
        show 0+2 = (2:ℕ) by decide, show 1+2 = (3:ℕ) by decide,
        show 2+2 = (4:ℕ) by decide, show 3+2 = (5:ℕ) by decide] at h2 h3 h4 h5
      linarith only [h2, h3, h4, h5, (div_pos hq hp)]
    _ = (1-1/W)*((Real.log W/(1-1/W)-1+3/5)/W + 1) := by
      generalize 1-1/W = q at hq ⊢
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hq.le

end Erdos287.Scheme10.KernelBox
