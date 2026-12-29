import Erdos287.Scheme19PrincipalAlignment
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


def centeredAt (B : Sites (Fin k) → ℕ) (P X : ℕ) (α t : ℝ)
    (n : ℕ) (w : ℕ × ℕ) (r : ℕ) : ℝ :=
  (if active B P α t X (n-1) w r then 1 else 0) -
  if highCond (B none*P) X α t w.1 r then
    unitMask (B none*P) (w.1*r) n / (w.1*r).totient else 0

def cellKernel (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (α t : ℝ) (j : ℕ) (b : Tuple) (r : ℕ) : ℝ :=
  ∑ v ∈ cartesian X j b, ∑ w ∈ V,
    (g w * centeredAt B P X α t (∏ i, v i) w r) * Scheme18Witness.weight X v

def cell (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) (b : Tuple) :=
  ∑ r ∈ Icc 1 ⌊level β X⌋₊, f r * cellKernel B P X V g α t j b r

def price (B : Sites (Fin k) → ℕ) (P X : ℕ) (g : (ℕ × ℕ) → ℝ)
    (f : ℕ → ℝ) (α t : ℝ) (w : ℕ × ℕ) (r n : ℕ) :=
  if highCond (B none*P) X α t w.1 r then
    g w * f r * (unitMask (B none*P) (w.1*r) n / (w.1*r).totient) else 0

theorem centered_index (n : ℕ) :
    (∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊, f r * (g w * centeredAt B P X α t n w r)) =
      rowFn B P X V g β f α t n -
      ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊, price B P X g f α t w r n := by
  rw [rowFn,terms,sum_filter,sum_product,←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  unfold price centeredAt
  dsimp only
  split_ifs <;> ring

theorem cell_exact (b : Tuple) :
    cell B P X V g β f α t j b =
      actualBox B P X V g β f α t j b -
      ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊,
        if highCond (B none*P) X α t w.1 r then
          g w * f r * (principalBox (B none*P) (w.1*r) X j b / (w.1*r).totient) else 0 := by
  rw [cell]
  simp_rw [cellKernel,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ v ∈ cartesian X j b,
        (rowFn B P X V g β f α t (∏ i, v i) -
          ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊, price B P X g f α t w r (∏ i, v i)) *
            Scheme18Witness.weight X v := by
      apply sum_congr rfl
      intro v _
      rw [←centered_index,sum_comm]
      simp only [sum_mul,mul_assoc]
    _ = _ := by
      simp_rw [sub_mul,sum_mul]
      rw [sum_sub_distrib,sum_comm (s:=cartesian X j b) (t:=V)]
      refine congrArg (fun x => actualBox B P X V g β f α t j b - x) ?_
      apply sum_congr rfl
      intro w _
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      by_cases q : highCond (B none*P) X α t w.1 r
      · simp only [price,if_pos q,principalBox,sum_div,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · simp [price,q]

theorem cells_centered :
    (∑ b ∈ strictInteriorBoxes X j, cell B P X V g β f α t j b) =
    (∑ b ∈ strictInteriorBoxes X j, actualBox B P X V g β f α t j b) -
      aligned B P X V g β f α t j := by
  simp_rw [cell_exact]
  rw [sum_sub_distrib,sum_comm (s:=strictInteriorBoxes X j) (t:=V)]
  congr 1
  unfold aligned
  dsimp only
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases q : highCond (B none*P) X α t w.1 r
  · simp only [if_pos q,principalSum,sum_div,mul_sum]
  · simp [q]

theorem centered_reduction (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (p : Strip β α t) (a : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g → MainWeight (level β X) f →
      |splitBlock B none (some none) P X V g β f false α t -
       ∑ b ∈ strictInteriorBoxes X j, cell B P X V g β f α t j b| ≤ 2*(X/(log X)^a) := by
  filter_upwards [principal_alignment sys fix mx p a,actual_alignment sys fix mx a β α t] with j pr ar
  filter_upwards [pr,ar] with X a₁ a₂ V g f good main
  rw [high_split,cells_centered]
  have h := abs_le.mp (a₁ V g f good main)
  have y := abs_le.mp (a₂ V g f good main)
  exact abs_le.mpr (by constructor <;> linarith)

end
end Erdos287.Scheme19Rect
