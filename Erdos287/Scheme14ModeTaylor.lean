import Erdos287.Scheme14FourierDefs

/-! Centering removes the linear sine term in each Bernoulli characteristic factor. -/
namespace Erdos287.Scheme14Mode
open Real Finset Scheme14Fourier
noncomputable section

variable {ρ u x : ℝ}

theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_mul (x y : ℝ) : phase x * phase y = phase (x+y) := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, phase (f i)) = phase (∑ i ∈ s, f i) := by
  unfold phase
  rw [Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

def centered (ρ u : ℝ) := factor ρ u * phase (-ρ*u)

theorem centered_eq (ρ u : ℝ) :
    centered ρ u = ((1-ρ:ℝ):ℂ)*phase (-ρ*u) + ρ*phase ((1-ρ)*u) := by
  unfold centered factor
  rw [add_mul,mul_assoc,phase_mul,show u + -ρ*u = (1-ρ)*u by ring,
    Complex.ofReal_sub,Complex.ofReal_one]

theorem centered_re (ρ u : ℝ) :
    (centered ρ u).re = (1-ρ)*cos (ρ*(2*π*u)) + ρ*cos ((1-ρ)*(2*π*u)) := by
  rw [centered_eq]
  simp only [Complex.add_re,Complex.re_ofReal_mul,phase,Complex.exp_ofReal_mul_I_re]
  rw [show 2*π*(-ρ*u) = -(ρ*(2*π*u)) by ring,
    show 2*π*((1-ρ)*u) = (1-ρ)*(2*π*u) by ring,cos_neg]

theorem centered_im (ρ u : ℝ) :
    (centered ρ u).im =
      (1-ρ)*(ρ*(2*π*u)-sin (ρ*(2*π*u))) -
      ρ*((1-ρ)*(2*π*u)-sin ((1-ρ)*(2*π*u))) := by
  rw [centered_eq]
  simp only [Complex.add_im,Complex.im_ofReal_mul,phase,Complex.exp_ofReal_mul_I_im]
  rw [show 2*π*(-ρ*u) = -(ρ*(2*π*u)) by ring,
    show 2*π*((1-ρ)*u) = (1-ρ)*(2*π*u) by ring,sin_neg]
  ring

theorem real_lower (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (ha : |2*π*u| ≤ 1) :
    1/2 ≤ (centered ρ u).re := by
  have b (t : ℝ) (h : 0 ≤ t) (l : t ≤ 1) : 1/2 ≤ cos (t*(2*π*u)) := by
    have a : |t*(2*π*u)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg h]
      exact mul_le_one₀ l (abs_nonneg _) ha
    have q := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs,one_pow] at q
    exact le_trans (by linarith only [q]) Real.one_sub_sq_div_two_le_cos
  rw [centered_re]
  have p := sub_nonneg.mpr hu
  linarith only [mul_le_mul_of_nonneg_left (b ρ hp hu) p,
    mul_le_mul_of_nonneg_left (b (1-ρ) p (by linarith)) hp]

theorem imag_upper (hp : 0 ≤ ρ) (hu : ρ ≤ 1) :
    |(centered ρ u).im| ≤ ρ*(1-ρ)*|2*π*u|^3/6 := by
  have b (t : ℝ) (h : 0 ≤ t) (l : t ≤ 1) :
      |t*(2*π*u)-sin (t*(2*π*u))| ≤ t^2*|2*π*u|^3/6 := by
    refine (Real.abs_sub_sin_le _).trans ?_
    rw [abs_mul,abs_of_nonneg h,mul_pow]
    have p : t^3 ≤ t^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) l
    gcongr
  rw [centered_im]
  refine (abs_sub _ _).trans ?_
  have p := sub_nonneg.mpr hu
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg p]
  refine (add_le_add (mul_le_mul_of_nonneg_left (b ρ hp hu) p)
    (mul_le_mul_of_nonneg_left (b (1-ρ) p (by linarith)) hp)).trans_eq ?_
  ring

theorem centered_error (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (ha : |2*π*u| ≤ 1) :
    ‖centered ρ u - ((‖centered ρ u‖:ℝ):ℂ)‖ ≤ ‖centered ρ u‖ * (ρ*|2*π*u|^3) := by
  let z := centered ρ u
  have b : 1/2 ≤ z.re := real_lower hp hu ha
  have l : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have p : ‖z‖ ≤ z.re + |z.im| := by
    simpa only [abs_of_nonneg (show 0 ≤ z.re by linarith only [b])] using
      Complex.norm_le_abs_re_add_abs_im z
  refine (Complex.norm_le_abs_re_add_abs_im (z - (‖z‖:ℂ))).trans ?_
  rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr l)]
  have t : |z.im| ≤ ρ*(1-ρ)*|2*π*u|^3/6 := imag_upper hp hu
  have w : 0 ≤ ρ*|2*π*u|^3 := by positivity
  change _ ≤ ‖z‖ * _
  linarith only [p,t,w,mul_nonneg hp w,mul_le_mul_of_nonneg_right (b.trans l) w]

end
end Erdos287.Scheme14Mode
