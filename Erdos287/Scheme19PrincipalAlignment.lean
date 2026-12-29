import Erdos287.Scheme19PrincipalBox
import Erdos287.Scheme19PrincipalHarmonic
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

theorem principal_alignment (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (p : Strip β α t) (a : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g → MainWeight (level β X) f →
      |aligned B P X V g β f α t j - mainTerm B P X V g β f α t| ≤ (X:ℝ)/(log X)^a := by
  let D := a+harmonicPower k+1
  filter_upwards [unit_comparison sys fix mx D] with j h
  filter_upwards [h,harmonic_absorb k a] with X hh fee
  intro V g f good main
  have lg := zero_lt_one.trans_le fee.2.1
  let F := B none*P
  let I := Icc 1 ⌊level β X⌋₊
  let R := 2*((X:ℝ)/(log X)^D)
  have rn : 0 ≤ R := by unfold R; positivity
  have toll (w : ℕ × ℕ) (hw : w ∈ V) (r : ℕ) (hr : r ∈ I) :
      |(if highCond F X α t w.1 r then
          g w * f r * (principalSum F (w.1*r) X j / (w.1*r).totient) else 0) -
        (if ¬(r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t) ∧ r.Coprime F ∧ r.Coprime w.1 then
          g w * f r * (X / ((F.totient:ℝ)*(w.1*r).totient)) else 0)| ≤
          |g w*f r|/((w.1*r).totient:ℝ)*R := by
    obtain ⟨lo,hi⟩ := modulus_high p fee.1 good hw hr
    by_cases u : highCond F X α t w.1 r
    · rw [if_pos u]
      unfold highCond at u
      rw [if_pos u,←mul_sub,div_mul_eq_div_div,←sub_div,abs_mul,abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (w.1*r).totient)]
      rw [←mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hh _ lo hi)
        (abs_nonneg _)) (by positivity)
    · rw [if_neg u]
      unfold highCond at u
      rw [if_neg u,sub_self,abs_zero]
      positivity
  apply le_trans _ fee.2.2
  apply le_trans _ (mul_le_mul_of_nonneg_right (harmonic_roots sys p fee.1 good main) rn)
  unfold aligned mainTerm
  dsimp only
  rw [←sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro w hw
  rw [←sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (toll w hw))

def actualBox (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) (b : Tuple) :=
  ∑ v ∈ cartesian X j b, rowFn B P X V g β f α t (∏ k, v k) * Scheme18Witness.weight X v

theorem actual_alignment (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (a : ℕ) (β α t : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g → MainWeight (level β X) f →
      |(∑ b ∈ strictInteriorBoxes X j, actualBox B P X V g β f α t j b) -
       (∑ i ∈ range X, entry B P X V g β f α t i)| ≤ X/(log X)^a := by
  filter_upwards [restricted_replacement sys fix mx a] with j h
  filter_upwards [h] with X hh V g f good main
  have u := hh.2 (rowFn B P X V g β f α t) (fun i _ => rowFn_bound fix good main i t)
  simp_rw [rowFn_identity] at u
  exact u

end
end Erdos287.Scheme19Rect
