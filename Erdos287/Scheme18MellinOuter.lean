import Erdos287.Scheme18MellinScale

namespace Erdos287.Scheme18Mellin
open Real MeasureTheory Set Filter Scheme18Poisson Scheme17Outer
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

variable {ι κ : Type} {Φ : ℝ → ℂ} {x y : ℝ}

theorem separate (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    character (x*y) t = character x t * character y t := by
  unfold character
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hx hy).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ←Complex.exp_add,←Complex.ofReal_log hx.le,←Complex.ofReal_log hy.le,
    ←Complex.ofReal_log (mul_pos hx hy).le,Real.log_mul hx.ne' hy.ne',
    Complex.ofReal_add,add_mul]

theorem separate_power (hx : 0 < x) (a t : ℝ) :
    character (x^a) t = character x (t*a) := by
  unfold character
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx a).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ←Complex.ofReal_log hx.le,←Complex.ofReal_log (Real.rpow_pos_of_pos hx a).le,Real.log_rpow hx]
  push_cast
  ring_nf

def innerMode (R : ι → Finset κ) (b : ι → κ → ℂ) (u : ι → κ → ℝ)
    (τ : ℝ) (i : ι) := ∑ j ∈ R i, b i j * character (u i j) τ

/-- The Mellin cost is independent of the logarithmic dilation a.
The second moment bound is required only for the separated inner sum. -/
theorem mellin_outer_cauchy (h : Cutoff Φ) (A T : Finset ι) (sub : A ⊆ T)
    (R : ι → Finset κ) (w : ι → ℂ) (b : ι → κ → ℂ) (y z c d : ι → ℝ)
    (u : ι → κ → ℝ) (a B : ℝ) (bn : 0 ≤ B)
    (pos : ∀ i ∈ A, 0 < y i ∧ 0 < z i)
    (sp : ∀ i ∈ A, ∀ j ∈ R i, 0 < u i j)
    (core : ∀ i ∈ A, c i ∈ Set.Icc (6/5:ℝ) (9/5) ∧ d i ∈ Set.Icc (6/5:ℝ) (9/5))
    (bd : ∀ τ : ℝ, ∑ i ∈ T, plateau (c i) * plateau (d i) * ‖innerMode R b u τ i‖^2 ≤ B) :
    ‖∑ i ∈ A, ∑ j ∈ R i, (w i * b i j) * Φ ((y i * z i * u i j)^a)‖ ≤
      mass Φ 0 * √((∑ i ∈ A, ‖w i‖^2) * B) := by
  let x i j := (y i * z i * u i j)^a
  have xp (i) (hi : i ∈ A) (j) (hj : j ∈ R i) : 0 < x i j :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (pos i hi).1 (pos i hi).2) (sp i hi j hj)) _
  let f i j t := (w i * b i j) * residue Φ (x i j) t
  have fi (i) (hi : i ∈ A) (j) (hj : j ∈ R i) : Integrable (f i j) :=
    (residue_integrable h (xp i hi j hj)).const_mul _
  have eq : (∫ t, ∑ i ∈ A, ∑ j ∈ R i, f i j t) =
      ∑ i ∈ A, ∑ j ∈ R i, (w i * b i j) * Φ ((y i * z i * u i j)^a) := by
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fi i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fi i hi)]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [integral_const_mul,cutoff_inversion h (xp i hi j hj)]
  rw [←eq,mass_zero,←integral_mul_const]
  apply norm_integral_le_of_norm_le ((line_integrable h 0).norm.mul_const _)
  refine Eventually.of_forall fun t => ?_
  let τ := 2*π*t*a
  let F := innerMode R b u τ
  have e : (∑ i ∈ A, ∑ j ∈ R i, f i j t) =
      line Φ 0 t * ∑ i ∈ A, w i * (character (y i) τ * character (z i) τ * F i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold F innerMode
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hx := (pos i hi).1
    have hz := (pos i hi).2
    have hu := sp i hi j hj
    unfold f residue x τ
    rw [separate_power (mul_pos (mul_pos hx hz) hu),separate (mul_pos hx hz) hu,separate hx hz]
    ring
  rw [e,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact (outer_cauchy A T sub w F y z c d τ τ pos core).trans
    (mul_le_mul_of_nonneg_left (bd τ) (by positivity))

end
end Erdos287.Scheme18Mellin

