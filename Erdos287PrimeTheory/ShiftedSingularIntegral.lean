import Mathlib

/-! Uniform archimedean factor for the two dyadic intervals. The Fourier transform
of interval indicators follows the proof of open-math-agents, Erdős 287 prime
variant R1.H1, child 3. The second interval and the shift vary here. -/
namespace Erdos287PrimeTheory.ShiftedPairVariance.Archimedean
open Filter MeasureTheory Set
open scoped FourierTransform Convolution Topology
noncomputable section

def phase (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def intervalIndicator (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator (fun _ => 1)

private lemma intervalIndicator_integrable (a b : ℝ) :
    Integrable (intervalIndicator a b) := by
  rw [intervalIndicator, integrable_indicator_iff measurableSet_Icc]
  exact continuous_const.integrableOn_Icc

theorem fourier_interval (a b t : ℝ) :
    𝓕 (intervalIndicator a b) t = ∫ x in Icc a b, phase (-(x * t)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc a b
  · simp only [intervalIndicator, indicator_of_mem hx, smul_eq_mul, mul_one, phase]
    congr 1
    push_cast
    ring
  · simp [intervalIndicator, indicator_of_notMem hx]

private lemma as_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, f x) = ∫ x in a..b, f x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma norm_fourier_interval_le {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ‖𝓕 (intervalIndicator a b) t‖ ≤ b - a := by
  rw [fourier_interval, as_intervalIntegral _ hab]
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun x => phase (-(x * t))) (C := 1)
      (fun x _ => (norm_phase _).le))

private lemma norm_fourier_interval_decay {a b t : ℝ} (hab : a ≤ b) (ht : t ≠ 0) :
    ‖𝓕 (intervalIndicator a b) t‖ ≤ |t|⁻¹ := by
  let c : ℂ := ↑(-(2 * Real.pi * t)) * Complex.I
  have hcoef (x : ℝ) : phase (-(x * t)) = Complex.exp (c * ↑x) := by
    unfold phase c
    push_cast
    congr 1
    ring
  have hc : c ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht))) Complex.I_ne_zero
  have hcn : ‖c‖ = (2 * Real.pi) * |t| := by
    simp [c, abs_of_nonneg Real.pi_pos.le]
  rw [fourier_interval, as_intervalIntegral _ hab]
  simp_rw [hcoef]
  rw [integral_exp_mul_complex hc, norm_div, hcn]
  have hnum : ‖Complex.exp (c * ↑b) - Complex.exp (c * ↑a)‖ ≤ 2 := by
    rw [← hcoef, ← hcoef]
    simpa only [norm_phase, one_add_one_eq_two] using norm_sub_le (phase (-(b * t))) (phase (-(a * t)))
  have ht' := abs_pos.mpr ht
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * |t|)).2
  have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc
    (2 : ℝ) ≤ 2 * Real.pi := hpi
    _ = |t|⁻¹ * (2 * Real.pi * |t|) := by field_simp <;> ring

def kernel (t : ℝ) : ℂ :=
  𝓕 (intervalIndicator 1 2) t * 𝓕 (intervalIndicator (-2) (-1)) t

private lemma continuous_kernel : Continuous kernel := by
  have h (a b : ℝ) : Continuous (𝓕 (intervalIndicator a b)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (ContinuousLinearMap.continuous₂ (innerSL ℝ)) (intervalIndicator_integrable a b)
  exact (h 1 2).mul (h (-2) (-1))

private lemma norm_kernel (t : ℝ) : ‖kernel t‖ ≤ 4 * (1 + t ^ 2)⁻¹ := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  by_cases ht : t ^ 2 ≤ 1
  · have h₁ : ‖𝓕 (intervalIndicator 1 2) t‖ ≤ 1 := by
      convert norm_fourier_interval_le (a := 1) (b := 2) (by norm_num) t using 1 <;> norm_num
    have h₂ : ‖𝓕 (intervalIndicator (-2) (-1)) t‖ ≤ 2 := by
      have e := norm_fourier_interval_le (a := -2) (b := -1) (by norm_num) t
      norm_num at e ⊢
      linarith
    rw [kernel, norm_mul, ← div_eq_mul_inv]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans ?_
    apply (le_div_iff₀ hden).2
    linarith
  · have ht' : t ≠ 0 := by intro h; simp [h] at ht
    have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht'
    rw [kernel, norm_mul, ← div_eq_mul_inv]
    refine (mul_le_mul (norm_fourier_interval_decay (by norm_num) ht')
      (norm_fourier_interval_decay (by norm_num) ht') (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_two, inv_pow, sq_abs, ← one_div]
    apply (div_le_div_iff₀ hsq hden).2
    linarith

private lemma integrable_majorant :
    Integrable (fun t : ℝ => 4 * (1 + t ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.const_mul _

private lemma integrable_kernel : Integrable kernel :=
  integrable_majorant.mono' continuous_kernel.aestronglyMeasurable (ae_of_all _ norm_kernel)

theorem full_shifted_integral (s : ℝ) : 𝓕⁻ kernel s = (max (min 2 (s+2) - max 1 (s+1)) 0 : ℝ) := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let f := intervalIndicator 1 2
  let g := intervalIndicator (-2) (-1)
  have hf : Integrable f := intervalIndicator_integrable _ _
  have hg : Integrable g := intervalIndicator_integrable _ _
  have hfg : 𝓕 (f ⋆[L] g) = kernel := funext (Real.fourier_mul_convolution_eq hf hg)
  have hconv (s : ℝ) :
      (f ⋆[L] g) s = ↑(max (min 2 (s + 2) - max 1 (s+1)) 0) := by
    rw [MeasureTheory.convolution_def]
    have hi (x : ℝ) :
        L (f x) (g (s - x)) =
          (Icc (max 1 (s+1)) (min 2 (s + 2))).indicator (fun _ : ℝ => (1 : ℂ)) x := by
      by_cases h₁ : x ∈ Icc (1 : ℝ) 2 <;> by_cases h₂ : s - x ∈ Icc (-2 : ℝ) (-1)
      · have hx : x ∈ Icc (max 1 (s+1)) (min 2 (s + 2)) :=
          ⟨max_le h₁.1 (by linarith [h₂.2]), le_min h₁.2 (by linarith [h₂.1])⟩
        simp [L, f, g, intervalIndicator, h₁, h₂, hx]
      · have hx : x ∉ Icc (max 1 (s+1)) (min 2 (s + 2)) := fun h =>
          h₂ ⟨by linarith [le_min_iff.mp h.2 |>.2], by linarith [max_le_iff.mp h.1 |>.2]⟩
        simp [L, f, g, intervalIndicator, h₁, h₂, hx]
      · have hx : x ∉ Icc (max 1 (s+1)) (min 2 (s + 2)) := fun h =>
          h₁ ⟨(max_le_iff.mp h.1).1, (le_min_iff.mp h.2).1⟩
        simp [L, f, g, intervalIndicator, h₁, h₂, hx]
      · have hx : x ∉ Icc (max 1 (s+1)) (min 2 (s + 2)) := fun h =>
          h₁ ⟨(max_le_iff.mp h.1).1, (le_min_iff.mp h.2).1⟩
        simp [L, f, g, intervalIndicator, h₁, h₂, hx]
    simp_rw [hi]
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
    simp [Complex.real_smul]
  have hc : Continuous (f ⋆[L] g) := by
    have heq : (f ⋆[L] g) = fun s : ℝ => ↑(max (min 2 (s + 2) - max 1 (s+1)) 0) :=
      funext hconv
    rw [heq]
    fun_prop
  have hi := (hf.integrable_convolution L hg).fourierInv_fourier_eq
    (hfg.symm ▸ integrable_kernel) (v := s) hc.continuousAt
  rw [hfg, hconv] at hi
  exact hi


/-- The product of the two interval transforms, integrated only over the
central arc. The change of variable from q to 2q contributes the factor 1/2. -/
def truncated (R s : ℝ) : ℂ :=
  (∫ t in Icc (-R) R, phase (t*s) * kernel t) / 2

theorem uniform_truncated_lower :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s| ≤ 1/4 → 1/3 ≤ (truncated R s).re := by
  have full (s : ℝ) :
      ∫ t, phase (t*s) * kernel t = (max (min 2 (s+2) - max 1 (s+1)) 0 : ℝ) := by
    have e := full_shifted_integral s
    rw [Real.fourierInv_eq'] at e
    simpa [phase, Real.inner_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using e
  have cover := aecover_Icc (μ:=volume) (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot)
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have tend := cover.integral_tendsto_of_countably_generated integrable_kernel.norm
  have small := tend.eventually (lt_mem_nhds (show (∫ t, ‖kernel t‖) - 1/12 < ∫ t, ‖kernel t‖ by linarith))
  filter_upwards [small] with R hR
  intro s hs
  let g := fun t => phase (t*s) * kernel t
  have gn (t : ℝ) : ‖g t‖ = ‖kernel t‖ := by simp [g,norm_mul,norm_phase]
  have gi : Integrable g := integrable_kernel.norm.mono' (by
    have hp : Continuous (fun t : ℝ => phase (t*s)) := by unfold phase; fun_prop
    exact (hp.mul continuous_kernel).aestronglyMeasurable) (ae_of_all _ fun t => (gn t).le)
  have ht := norm_integral_le_integral_norm (μ:=volume.restrict (Icc (-R) R)ᶜ) g
  simp_rw [gn] at ht
  rw [setIntegral_compl measurableSet_Icc integrable_kernel.norm] at ht
  have he := integral_add_compl (μ:=volume) (s:=Icc (-R) R) measurableSet_Icc gi
  have re := congrArg Complex.re he
  change _ + _ = _ at re
  rw [show (∫ t, g t) = _ from full s] at re
  have hib := Complex.abs_re_le_norm (∫ t in (Icc (-R) R)ᶜ, g t)
  have tail := (le_abs_self _).trans (hib.trans ht)
  have ov : 3/4 ≤ max (min 2 (s+2) - max 1 (s+1)) 0 := by
    obtain ⟨sl,su⟩ := abs_le.mp hs
    apply le_trans _ (le_max_left _ _)
    rcases le_total s 0 with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  change _ ≤ ((∫ t in Icc (-R) R, g t)/2).re
  simp only [Complex.div_ofNat_re]
  simp only [Complex.add_re,Complex.ofReal_re] at re
  change (∫ t, ‖kernel t‖) - 1/12 < ∫ t in Icc (-R) R, ‖kernel t‖ at hR
  linarith
end
end Erdos287PrimeTheory.ShiftedPairVariance.Archimedean
