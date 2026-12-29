import Erdos287.Scheme16BilinearNorms
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A continuous family of separated forms can supply the finite family
in the high-modulus transfer. No measurability of the packet-valued map
is needed beyond integrability of the two scalar functions. -/
namespace Erdos287.Scheme16Dispersion
open MeasureTheory Filter Scheme15Spectral
noncomputable section

theorem select_integral_ratio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x)
    (pos : 0 < ∫ x, f x ∂μ) :
    ∃ x, 0 < f x ∧ (∫ y, f y ∂μ) * g x ≤ (∫ y, g y ∂μ) * f x := by
  let S := ∫ y, f y ∂μ
  let B := ∫ y, g y ∂μ
  let d := fun x => S * g x - B * f x
  have di : Integrable d μ := (hg.const_mul S).sub (hf.const_mul B)
  have dz : ∫ x, d x ∂μ = 0 := by
    dsimp [d]
    rw [integral_sub (hg.const_mul S) (hf.const_mul B),
        integral_const_mul, integral_const_mul]
    change S * B - B * S = 0
    ring
  by_contra bad
  push Not at bad
  have dn : 0 ≤ d := by
    intro x
    change 0 ≤ S * g x - B * f x
    by_cases posx : 0 < f x
    · exact sub_nonneg.mpr (bad x posx).le
    · rw [le_antisymm (not_lt.mp posx) (fn x), mul_zero, sub_zero]
      exact mul_nonneg pos.le (gn x)
  have depr := (integral_eq_zero_iff_of_nonneg dn di).mp dz
  have zero : f =ᵐ[μ] 0 := by
    filter_upwards [depr] with x hx
    change S * g x - B * f x = 0 at hx
    exact le_antisymm (le_of_not_gt fun ph =>
      (ne_of_gt (bad x ph)) (sub_eq_zero.mp hx)) (fn x)
  exact pos.ne' ((integral_eq_zero_iff_of_nonneg fn hf).mpr zero)

theorem family_of_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {model : Model} {A : ℕ → ℝ} {X : ℕ} {t : ℝ}
    (P : Ω → Packet) (pref mass : Ω → ℝ)
    (ok : ∀ x, 0 ≤ pref x ∧ Valid A (P x) ∧ scale (P x) ≤ (X:ℝ)^100 ∧
      model (P x) (pref x) (mass x))
    (mn : ∀ x, 0 ≤ mass x) (mi : Integrable mass μ)
    (fi : Integrable (fun x => pref x * ‖form (P x)‖^2) μ)
    (budget : (∫ x, mass x ∂μ) ≤ (X:ℝ)^(t/4)) :
    Family model A X t (∫ x, pref x * ‖form (P x)‖^2 ∂μ) := by
  let f := fun x => pref x * ‖form (P x)‖^2
  have fn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (ok x).1 (sq_nonneg _)
  let S := ∫ x, f x ∂μ
  have sn : 0 ≤ S := integral_nonneg fn
  rcases eq_or_lt_of_le sn with h | h
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x => x.elim0, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h.symm
  obtain ⟨x,hx,avg⟩ := select_integral_ratio fi mi fn mn h
  refine ⟨1, fun _ => P x, fun _ => S / f x, fun _ => pref x, fun _ => mass x,
    fun _ => ⟨div_nonneg sn hx.le, ok x⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_one, div_mul_eq_mul_div]
    exact ((div_le_iff₀ hx).mpr avg).trans budget
  · rw [Fin.sum_univ_one, mul_assoc]
    exact (div_mul_cancel₀ S hx.ne').symm

end
end Erdos287.Scheme16Dispersion
