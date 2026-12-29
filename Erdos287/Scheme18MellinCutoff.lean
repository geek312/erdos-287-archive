import Erdos287.Scheme18MellinLine
import Erdos287.Scheme17OuterCauchyMajorant

namespace Erdos287.Scheme18Mellin
open Real MeasureTheory Set Filter Scheme18Poisson Scheme17Outer
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

def residue (Φ : ℝ → ℂ) (x t : ℝ) : ℂ := character x (2*π*t) * line Φ 0 t

def mass (Φ : ℝ → ℂ) (k : ℕ) : ℝ := ∫ t, |t|^k * ‖line Φ 0 t‖

variable {Φ : ℝ → ℂ} {x T : ℝ}

theorem mass_nonneg (Φ : ℝ → ℂ) (k : ℕ) : 0 ≤ mass Φ k :=
  integral_nonneg (fun _ => by positivity)

theorem mass_zero (Φ : ℝ → ℂ) : mass Φ 0 = ∫ t, ‖line Φ 0 t‖ := by simp [mass]

theorem character_exp (hx : 0 < x) (t : ℝ) :
    character x (2*π*t) = Complex.exp (↑(2*π*inner ℝ t (-log x)) * Complex.I) := by
  rw [character,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,Real.inner_apply]
  push_cast
  ring_nf

theorem residue_norm (hx : 0 < x) (Φ : ℝ → ℂ) (t : ℝ) :
    ‖residue Φ x t‖ = ‖line Φ 0 t‖ := by
  rw [residue,norm_mul,character_norm hx,one_mul]

theorem residue_integrable (h : Cutoff Φ) (hx : 0 < x) :
    Integrable (residue Φ x) := by
  apply (line_integrable h 0).bdd_mul (c:=1)
  · apply Continuous.aestronglyMeasurable
    simp_rw [character_exp hx,Real.inner_apply]
    fun_prop
  · exact Eventually.of_forall fun _ => (character_norm hx _).le

theorem cutoff_inversion (h : Cutoff Φ) (hx : 0 < x) :
    (∫ t, residue Φ x t) = Φ x := by
  have inv := log_inversion h 0 (-log x)
  rw [Real.fourierInv_eq',logWeight,neg_neg,neg_zero,zero_mul,Real.exp_zero,
    Real.exp_log hx,one_smul] at inv
  simpa only [residue,character_exp hx,smul_eq_mul] using inv

theorem cutoff_tail (h : Cutoff Φ) (ht : 0 < T) (k : ℕ) :
    (∫ t in (Set.Icc (-T) T)ᶜ, ‖line Φ 0 t‖) ≤ mass Φ k / T^k := by
  rw [le_div_iff₀ (by positivity),←integral_mul_const]
  have mi := moment_integrable h 0 k
  refine le_trans ?_ (setIntegral_le_integral (s:=(Set.Icc (-T) T)ᶜ) mi
    (Eventually.of_forall fun t => by positivity))
  refine setIntegral_mono_on ((line_integrable h 0).norm.mul_const _).integrableOn
    mi.integrableOn measurableSet_Icc.compl ?_
  intro t h'
  have u : T ≤ |t| :=
    le_of_not_gt fun h => h' (Set.mem_Icc.mpr ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le u _) (norm_nonneg _)

theorem cutoff_truncation (h : Cutoff Φ) (hx : 0 < x) (ht : 0 < T) (k : ℕ) :
    ‖Φ x - ∫ t in Set.Icc (-T) T, residue Φ x t‖ ≤ mass Φ k / T^k := by
  rw [← cutoff_inversion h hx,
    ← integral_add_compl measurableSet_Icc (residue_integrable h hx) (s:=Set.Icc (-T) T),
    add_sub_cancel_left]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [residue_norm hx]
  exact cutoff_tail h ht k

theorem fixed_test_cutoff : Cutoff test := by
  obtain ⟨_,h⟩ := fixed_smooth
  exact ⟨h.1,1,2,one_pos,h.2.1.trans Set.Ioc_subset_Icc_self⟩

end
end Erdos287.Scheme18Mellin

