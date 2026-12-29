import Erdos287.Scheme18MellinCutoff

namespace Erdos287.Scheme18Mellin
open Real MeasureTheory Set Filter Scheme18Poisson Scheme17Outer
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

variable {Φ : ℝ → ℂ} {x y a : ℝ}

/-- A change of location and width on the logarithmic axis. -/
def rescale (Φ : ℝ → ℂ) (y a x : ℝ) := Φ ((x/y)^a)

theorem fourier_shift (f : ℝ → ℂ) (v t : ℝ) :
    𝓕 (fun x => f (x+v)) t =
    Complex.exp (↑(2*π*v*t) * Complex.I) * 𝓕 f t := by
  rw [fourier_real_eq_integral_exp_smul,fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun u : ℝ => Complex.exp (↑(2*π*v*t) * Complex.I) *
    (Complex.exp (↑(-2*π*u*t) * Complex.I) • f u)) v]
  congr 1
  ext1 u
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

theorem rescale_line (Φ : ℝ → ℂ) (hy : 0 < y) (ha : 0 < a) (t : ℝ) :
    line (rescale Φ y a) 0 t = Complex.exp (↑(2*π*log y*t) * Complex.I) *
      (((a⁻¹:ℝ):ℂ) * line Φ 0 (a⁻¹*t)) := by
  rw [line_fourier,line_fourier]
  have eq : logWeight (rescale Φ y a) 0 =
      fun u => logWeight Φ 0 ((u+log y)/a⁻¹) := by
    ext1 u
    have e : (rexp (-u)/y)^a = rexp (-((u+log y)/a⁻¹)) := by
      rw [Real.rpow_def_of_pos (by positivity),Real.log_div (by positivity) hy.ne',
        Real.log_exp,div_inv_eq_mul]
      ring_nf
    simp [logWeight,rescale,e]
  rw [eq]
  exact (fourier_shift (fun z => logWeight Φ 0 (z/a⁻¹)) (log y) t).trans
    (congrArg _ (transform_scaled _ (inv_pos.mpr ha) _))

theorem rescale_norm (Φ : ℝ → ℂ) (hy : 0 < y) (ha : 0 < a) (t : ℝ) :
    ‖line (rescale Φ y a) 0 t‖ = a⁻¹ * ‖line Φ 0 (a⁻¹*t)‖ := by
  rw [rescale_line Φ hy ha,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]

theorem rescale_mass (Φ : ℝ → ℂ) (hy : 0 < y) (ha : 0 < a) (k : ℕ) :
    mass (rescale Φ y a) k = a^k * mass Φ k := by
  unfold mass
  let g (t : ℝ) := |t|^k * ‖line Φ 0 t‖
  calc
    _ = ∫ t : ℝ, a^(k:ℕ) * a⁻¹ * g (a⁻¹*t) := by
      congr 1
      ext1 t
      unfold g
      rw [rescale_norm Φ hy ha,abs_mul,abs_of_pos (inv_pos.mpr ha),mul_pow,inv_pow]
      field_simp
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_mul_left g,inv_inv,abs_of_pos ha,smul_eq_mul]
      field_simp
      rfl

theorem rescale_integrable (h : Cutoff Φ) (hy : 0 < y) (ha : 0 < a) (k : ℕ) :
    Integrable (fun t => |t|^k * ‖line (rescale Φ y a) 0 t‖) := by
  have s := ((moment_integrable h 0 k).comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a^k*a⁻¹)
  convert s using 1
  ext1 t
  rw [rescale_norm Φ hy ha,abs_mul,abs_of_pos (inv_pos.mpr ha),mul_pow,inv_pow]
  field_simp

end
end Erdos287.Scheme18Mellin

