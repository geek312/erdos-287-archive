import verification.Scheme16Integral
import Erdos287.Scheme18MellinOuter

namespace Erdos287.Scheme18Mellin
open Real MeasureTheory Set Filter Scheme18Poisson Scheme17Outer
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

variable {ι κ : Type} {Φ : ℝ → ℂ}

/-- A single point suffices. No supremum or differentiability of F is used. -/
theorem select_mode {g L F : ℝ → ℂ} (gi : Integrable g) (li : Integrable L)
    (eq : ∀ t, g t = L t * F t) :
    ∃ t, ‖∫ x, g x‖ ≤ (∫ x, ‖L x‖) * ‖F t‖ := by
  by_cases h : 0 < ∫ x, ‖g x‖
  · obtain ⟨t,hp,he⟩ := Scheme16Dispersion.select_integral_ratio gi.norm li.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) h
    simp only [eq t,norm_mul] at hp he
    have hp' : 0 < ‖L t‖ := by
      by_contra! le
      exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg le (norm_nonneg _))
    refine ⟨t,(norm_integral_le_integral_norm _).trans ?_⟩
    exact le_of_mul_le_mul_right (he.trans_eq (by ring)) hp'
  · have hn : 0 ≤ ∫ x, ‖L x‖ := integral_nonneg fun _ => norm_nonneg _
    exact ⟨0,(norm_integral_le_integral_norm _).trans
      ((not_lt.mp h).trans (mul_nonneg hn (norm_nonneg _)))⟩

/-- Select one common Mellin frequency for a finite family of labelled fibres. -/
theorem common_frequency (h : Cutoff Φ) (A : Finset ι)
    (R : ι → Finset κ) (w : ι → ℂ) (b : ι → κ → ℂ) (y z : ι → ℝ)
    (u : ι → κ → ℝ) (a : ℝ)
    (pos : ∀ i ∈ A, 0 < y i ∧ 0 < z i)
    (sp : ∀ i ∈ A, ∀ j ∈ R i, 0 < u i j) :
    ∃ τ : ℝ, ‖∑ i ∈ A, ∑ j ∈ R i, (w i * b i j) * Φ ((y i * z i * u i j)^a)‖ ≤
      mass Φ 0 * ‖∑ i ∈ A, w i *
        (character (y i) τ * character (z i) τ * innerMode R b u τ i)‖ := by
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
  let g t := ∑ i ∈ A, ∑ j ∈ R i, f i j t
  have gi : Integrable g := integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (fi i hi))
  let P τ := ∑ i ∈ A, w i * (character (y i) τ * character (z i) τ * innerMode R b u τ i)
  have se (t : ℝ) : g t = line Φ 0 t * P (2*π*t*a) := by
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
    exact e
  obtain ⟨t,sel⟩ := select_mode (F:=fun t => P (2*π*t*a)) gi (line_integrable h 0) se
  rw [←eq,mass_zero]
  exact ⟨2*π*t*a,sel⟩

def cover (y : ℝ) := plateau (y/(5/6)) + plateau (y/(10/9))

theorem dyadic_cauchy (A T : Finset ι) (sub : A ⊆ T)
    (w F : ι → ℂ) (y z c d : ι → ℝ) (τ : ℝ)
    (pos : ∀ i ∈ A, 0 < y i ∧ 0 < z i)
    (dy : ∀ i ∈ A, c i ∈ Set.Icc (1:ℝ) 2 ∧ d i ∈ Set.Icc (1:ℝ) 2) :
    ‖∑ i ∈ A, w i * (character (y i) τ * character (z i) τ * F i)‖^2 ≤
    (∑ i ∈ A, ‖w i‖^2) * ∑ i ∈ T, cover (c i) * cover (d i) * ‖F i‖^2 := by
  have hc : (3/2:ℝ) ∈ Set.Icc (6/5:ℝ) (9/5) := by constructor <;> norm_num
  apply (outer_cauchy A A (Finset.Subset.refl _) w F y z (fun _ => 3/2)
    (fun _ => 3/2) τ τ pos (fun _ _ => ⟨hc,hc⟩)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nn (x : ℝ) : 0 ≤ cover x := add_nonneg plateau.nonneg plateau.nonneg
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    cover (c i)*cover (d i)*‖F i‖^2) sub (fun i _ _ =>
      mul_nonneg (mul_nonneg (nn _) (nn _)) (sq_nonneg _)))
  apply Finset.sum_le_sum
  intro i hi
  rw [plateau_one hc,one_mul]
  exact mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le (two_rescalings (dy i hi).1) (two_rescalings (dy i hi).2))
    (sq_nonneg _)
end
end Erdos287.Scheme18Mellin

