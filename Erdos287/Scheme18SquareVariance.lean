import Erdos287.Scheme18SquareZero
import Erdos287.Scheme15RoughDefs
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}


variable {ι : Type*} {F : ℕ}

/-- Each of the two short tuples remains a distinct summation label. -/
def shortCov (X : ℕ) (f : Fin k → Scheme15Rough.Factor) (r s : ℕ) (a : (ZMod F)ˣ)
    (h : ℕ) : ℂ :=
  if e : h ≠ 0 then
    letI : NeZero h := ⟨e⟩
    (∑ u : (ZMod h)ˣ, ∑ v : (ZMod h)ˣ,
      ∑ z ∈ Scheme15Rough.terms f, ∑ y ∈ Scheme15Rough.terms f,
      (if (a : ZMod F) = (Scheme15Rough.value z : ZMod F) ∧
          (u : ZMod h) = (Scheme15Rough.value z : ZMod h)
        then Scheme15Rough.weight X r f z else 0) *
      (if (a : ZMod F) = (Scheme15Rough.value y : ZMod F) ∧
          (v : ZMod h) = (Scheme15Rough.value y : ZMod h)
        then Scheme15Rough.weight X s f y else 0) *
      ((if (u:ZMod h) = (v:ZMod h) then (h.totient:ℂ) else 0) - 1)) / (h.totient:ℂ)
  else 0

theorem shortCov_eq (X : ℕ) (f : Fin k → Scheme15Rough.Factor) (r s : ℕ)
    (a : (ZMod F)ˣ) (h : ℕ) :
    shortCov X f r s a h = Scheme15Rough.covariance X f r s a h := by
  unfold shortCov Scheme15Rough.covariance
  split
  · simp only [Scheme7.centeredVariance,Scheme15Rough.classes,sum_mul_sum]
    simp only [sum_mul]
  · rfl

theorem variance_labels [NeZero F] (rv : Scheme15Rough.RoughShortTwistVariance) {δ : ℝ}
    (dp : 0 < δ) (du : δ < 1) (A C : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (f : Fin k → Scheme15Rough.Factor) (V : ℝ) (H r s : ℕ)
        (a : (ZMod F)ˣ) (I : Finset ι) (h : ι → ℕ) (c : ι → ℂ) (D : ℝ),
        Scheme15Rough.Admissible δ X f V H r s → 0 ≤ D →
        (∀ i ∈ I, h i ∈ Icc 1 H ∧ (h i).Coprime F) →
        (∀ d ∈ Icc 1 H, d.Coprime F →
            ∑ i ∈ I with h i = d, ‖c i‖ ≤ D*(d.divisors.card:ℝ)^C) →
        ‖∑ i ∈ I, c i * shortCov X f r s a (h i)‖ ≤ D * (b*V^2/(1+log X)^A) := by
  obtain ⟨b,bp,ev⟩ := rv F δ dp du A C
  refine ⟨b,bp,?_⟩
  filter_upwards [ev] with X est
  intro f V H r s a I h c D adm pos inc wt
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (est k f V H r s a adm) pos)
  let T := (Icc 1 H).filter fun d => d.Coprime F
  have room : ∀ i ∈ I, h i ∈ T := fun i hi => mem_filter.mpr (inc i hi)
  rw [←sum_fiberwise_of_maps_to room (fun i => ‖c i * shortCov X f r s a (h i)‖),
    Scheme15Rough.average,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (wt d (mem_filter.mp hd).1 (mem_filter.mp hd).2) (norm_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [norm_mul,shortCov_eq,(mem_filter.mp hi).2]

end
end Erdos287.Scheme18Witness

