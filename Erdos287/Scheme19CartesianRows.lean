import Erdos287.Scheme19CartesianCovariance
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

open Scheme17Double

variable {U : ℕ} {b : Tuple}

def shortPart (G : Finset (Fin 8)) (z : ModeLabel) := ∏ i ∈ G, z.2.1 i
def activePart (B : Sites (Fin k) → ℕ) (P X : ℕ) (α t : ℝ) (z : ModeLabel) : Prop :=
  active B P α t X ((∏ k, z.2.1 k)-1) z.2.2 (z.1.1*z.1.2)

theorem cartesian_actual_row (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (G : Finset (Fin 8)) {z : ModeLabel} (hz : z ∈ labels U X j b V)
    (ac : activePart B P X α t z) :
    let C := B (some none)
    Row z.2.2.1 z.1.2 (target (B none) C U) (C*z.2.2.2) z.1.1
      (outerKey C G z).2.2 (shortPart G z) := by
  intro C
  obtain ⟨rs,vw⟩ := mem_product.mp hz
  obtain ⟨r,s⟩ := mem_product.mp rs
  obtain ⟨v,w⟩ := mem_product.mp vw
  have rt := (good _ w).1
  have pos := Nat.mul_pos (mem_Icc.mp r).1 (mem_Icc.mp s).1
  have le := Nat.mul_le_mul (mem_Icc.mp r).2 (mem_Icc.mp s).2
  have vp : 0 < ∏ i, z.2.1 i := prod_pos fun i _ => (cartesian_slice v i).1
  unfold activePart active shifted at ac
  rw [Nat.sub_add_cancel vp,mul_comm z.1.1 z.1.2] at ac
  rw [mul_comm z.1.1 z.1.2] at pos le
  have eq : (outerKey C G z).2.2 * shortPart G z = C * ∏ i, z.2.1 i := by
    change (C * ∏ i ∈ Gᶜ, z.2.1 i) * (∏ i ∈ G, z.2.1 i) = _
    rw [mul_assoc,mul_comm (∏ i ∈ Gᶜ, z.2.1 i),prod_mul_prod_compl]
  refine ⟨ac.2.2.1.symm,(slope_unit sys rt.2.1 _).mul_right rt.2.2.2.1.symm,
    target_unit sys pos le ac.2.1,?_,?_⟩
  · rw [eq]
    exact ac.2.2.2.2.1.mul_left C
  · rw [eq]
    exact Nat.ModEq.add_right_cancel' (B none)
      (ac.2.2.2.2.2.trans (target_mod pos le).symm)

def rowMod (z : ModeLabel) := z.2.2.1*z.1.2*z.1.1
def overlap (z y : ModeLabel) := z.2.2.1*z.1.2*(z.1.1.gcd y.1.1)

theorem row_pos (good : GoodRoots B none (some none) P X α V g)
    {z : ModeLabel} (hz : z ∈ labels U X j b V) : 0 < rowMod z := by
  obtain ⟨rs,vw⟩ := mem_product.mp hz
  exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero
    (good _ (mem_product.mp vw).2).1.1.ne_zero) (mem_Icc.mp (mem_product.mp rs).2).1)
    (mem_Icc.mp (mem_product.mp rs).1).1

/-- This statement is for two actual congruence witnesses. The two mixed
terms and the comparison term are included in the period. -/
theorem actual_period (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (G : Finset (Fin 8)) {z y : ModeLabel} (hz : z ∈ labels U X j b V)
    (hy : y ∈ labels U X j b V) (az : activePart B P X α t z) (ay : activePart B P X α t y)
    (same : outerKey (B (some none)) G z = outerKey (B (some none)) G y) :
    let a := (outerKey (B (some none)) G z).2.2
    Realizes (overlap z y) (shortPart G z) (shortPart G y) (period (rowMod z) (rowMod y) a a) := by
  intro a
  have rz := cartesian_actual_row sys good G hz az
  have ry := cartesian_actual_row sys good G hy ay
  dsimp only at rz ry
  have hw : y.2.2 = z.2.2 := congrArg Prod.fst same.symm
  have hs : y.1.2 = z.1.2 := congrArg (fun o : Outer => o.2.1) same.symm
  have dp := row_pos good hz
  have ep := row_pos good hy
  unfold rowMod at dp ep ⊢
  rw [hw,hs] at ep ⊢
  rw [hw,hs,←same] at ry
  exact ⟨_,_,_,_,_,_,_,_,_,_,dp,ep,rz,ry,rfl,Nat.ModEq.refl _,Nat.ModEq.refl _,rfl⟩

end
end Erdos287.Scheme19Rect
