import Erdos287PrimeTheory.Scheme18MobiusDisk

namespace Erdos287PrimeTheory.Fusion
open OAI.LargePrimeGaps Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 2200000

lemma Gmu_analyticAt
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ Gmu s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact ((analyticAt_id.sub analyticAt_const).div
    ((poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt _)
    (poleRemovedL_ne_zero (1:DirichletCharacter ℂ 1) hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
noncomputable def GmuVertical
    (σ t : ℝ) : ℂ := Gmu (σ+2*π*t*I)
lemma GmuVertical_contDiff
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (GmuVertical σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ Gmu ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply Gmu_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [GmuVertical]
  congr 1
  ring
lemma GmuVertical_iteratedDeriv
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (GmuVertical σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n Gmu (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ Gmu ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply Gmu_analyticAt
    simpa using hσ
  have he : GmuVertical σ=(fun t : ℝ => Gmu ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [GmuVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma GmuVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ 
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (GmuVertical σ) t‖ ≤
          (D)*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := principal_muKernel_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [GmuVertical_iteratedDeriv hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*decayMajorant t) := by gcongr
    _ = _ := by ring
lemma GmuVertical_integrable
    {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (GmuVertical σ)) := by
  obtain ⟨D,hD,hb⟩ := GmuVertical_bound n
  exact integrable_of_decay_bound
    ((GmuVertical_contDiff hσ).continuous_iteratedDeriv n (by simp))
    (hb σ · hσ hσ2)
lemma Gmu_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ 
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ Gmu (1/x)‖ ≤
          D*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := GmuVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := GmuVertical_integrable hσ hσ2
  have hg := GmuVertical_contDiff hσ
  have hb' : (∫ t, ‖iteratedDeriv n (GmuVertical σ) t‖) ≤ D*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (GmuVertical σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D := by positivity
  calc
    _ ≤ x^σ*(D*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring

end
end Erdos287PrimeTheory.Fusion
