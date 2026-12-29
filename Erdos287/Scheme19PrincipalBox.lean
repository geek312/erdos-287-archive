import Erdos287.Scheme19BoundaryLoss
import Erdos287.Scheme19FixedSW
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


def unitMask (F d n : ℕ) : ℝ := if n ≡ 1 [MOD F] ∧ n.Coprime d then 1 else 0

def principalBox (F d X j : ℕ) (b : Tuple) : ℝ :=
  ∑ v ∈ cartesian X j b, unitMask F d (∏ k, v k) * Scheme18Witness.weight X v

def principalSum (F d X j : ℕ) := ∑ b ∈ strictInteriorBoxes X j, principalBox F d X j b

theorem unit_comparison (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (a : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ X*X →
       |principalSum (B none*P) d X j - (X:ℝ)/(B none*P).totient| ≤ 2*(X/(log X)^a) := by
  filter_upwards [restricted_replacement sys fix mx a] with j h
  let F := B none*P
  filter_upwards [h,fixedSW_unit F a (by unfold F;omega)] with X hh sw
  intro d dp dx
  have r := hh.2 (unitMask F d) (by
    intro i _
    apply le_trans _ (one_le_pow₀ (site_divisors fix i).1)
    unfold unitMask
    split <;> norm_num)
  change |principalSum F d X j - ∑ i ∈ range X, unitMask F d (i+1)*hb X (i+1)| ≤ _ at r
  simp only [unitMask,ite_mul,one_mul,zero_mul] at r
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add r (sw d dp dx))

def highCond (F X : ℕ) (α t : ℝ) (q r : ℕ) : Prop :=
  ¬(r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t) ∧ r.Coprime F ∧ r.Coprime q

def aligned (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) :=
  let F := B none*P
  ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊,
    if highCond F X α t w.1 r then
      g w * f r * (principalSum F (w.1*r) X j / (w.1*r).totient) else 0

end
end Erdos287.Scheme19Rect
