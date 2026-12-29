import Erdos287.Scheme18MellinSelect

namespace Erdos287.Scheme18Mellin
open Real MeasureTheory Set Filter Scheme18Poisson Scheme17Outer
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

variable {ι κ : Type} {Φ : ℝ → ℂ}

def box (T : Finset ι) (c d : ι → ℝ) (F : ι → ℂ) (r s : ℝ) :=
  ∑ i ∈ T, plateau (c i / r) * plateau (d i / s) * ‖F i‖^2

theorem select_rescalings (T : Finset ι) (c d : ι → ℝ) (F : ι → ℂ) :
    ∃ r ∈ ({5/6,10/9} : Set ℝ), ∃ s ∈ ({5/6,10/9} : Set ℝ),
    ∑ i ∈ T, cover (c i) * cover (d i) * ‖F i‖^2 ≤ 4 * box T c d F r s := by
  let G := box T c d F
  let p : ℝ := 5/6
  let q : ℝ := 10/9
  have eq : ∑ i ∈ T, cover (c i) * cover (d i) * ‖F i‖^2 =
      G p p + G p q + (G q p + G q q) := by
    unfold G box p q
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold cover; ring
  rw [eq]
  have hp : p ∈ ({5/6,10/9} : Set ℝ) := by simp [p]
  have hq : q ∈ ({5/6,10/9} : Set ℝ) := by simp [q]
  by_contra! h
  have a := h p hp p hp
  have b := h p hp q hq
  have e := h q hq p hp
  have f := h q hq q hq
  unfold G at a b e f
  linarith only [a,b,e,f]

/-- One common scalar frequency and one of four smooth rectangles suffice.
No moment hypothesis is imposed. The original witness index is retained. -/
theorem mellin_outer_select (h : Cutoff Φ) (A T : Finset ι) (sub : A ⊆ T)
    (R : ι → Finset κ) (w : ι → ℂ) (b : ι → κ → ℂ) (y z c d : ι → ℝ)
    (u : ι → κ → ℝ) (a : ℝ)
    (pos : ∀ i ∈ A, 0 < y i ∧ 0 < z i)
    (sp : ∀ i ∈ A, ∀ j ∈ R i, 0 < u i j)
    (dy : ∀ i ∈ A, c i ∈ Set.Icc (1:ℝ) 2 ∧ d i ∈ Set.Icc (1:ℝ) 2) :
    ∃ τ : ℝ, ∃ r ∈ ({5/6,10/9} : Set ℝ), ∃ s ∈ ({5/6,10/9} : Set ℝ),
    ‖∑ i ∈ A, ∑ j ∈ R i, (w i * b i j) * Φ ((y i * z i * u i j)^a)‖^2 ≤
      (mass Φ 0)^2 * ((∑ i ∈ A, ‖w i‖^2) * (4 * box T c d (innerMode R b u τ) r s)) := by
  obtain ⟨τ,e⟩ := common_frequency h A R w b y z u a pos sp
  obtain ⟨r,hr,s,hs,sel⟩ := select_rescalings T c d (innerMode R b u τ)
  refine ⟨τ,r,hr,s,hs,(pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_⟩
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (dyadic_cauchy A T sub w _ y z c d τ pos dy).trans
    (mul_le_mul_of_nonneg_left sel (by positivity))

end
end Erdos287.Scheme18Mellin

