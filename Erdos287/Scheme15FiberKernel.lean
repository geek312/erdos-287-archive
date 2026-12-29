import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-! An exact finite separation of a product constraint. On r ≤ X, s > 0
the comparison rs ≤ B is equivalent to r ≤ min(X, B / s). Translate
this ordered comparison to a cyclic interval without rounding logarithms. -/
namespace Erdos287.Scheme15Repair
open Finset ZMod AddChar
noncomputable section

variable {X : ℕ}

def halfBox (X : ℕ) (z : ZMod (2*X+1)) : ℂ :=
  if z.val ≤ X then 1 else 0

def boxWeight (X : ℕ) (h : ZMod (2*X+1)) : ℂ :=
  ((↑(2*X+1 : ℕ) : ℂ)⁻¹) * ∑ i ∈ range (X+1), stdAddChar h ^ i

def boxLeft (X : ℕ) (h : ZMod (2*X+1)) (r : ℕ) : ℂ :=
  stdAddChar (-(h * (r : ZMod (2*X+1))))

def boxRight (X : ℕ) (h : ZMod (2*X+1)) (B s : ℕ) : ℂ :=
  stdAddChar (-(h * (↑(X - min X (B/s)) : ZMod (2*X+1))))

theorem halfBox_transform (h : ZMod (2*X+1)) :
    dft (halfBox X) (-h) = ∑ i ∈ range (X+1), stdAddChar h ^ i := by
  simp only [dft_apply,halfBox,mul_neg,neg_neg,smul_eq_mul,mul_ite,mul_one,mul_zero,
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hz).2)
  · intro a _ b _ e
    exact ZMod.val_injective _ e
  · intro i hi
    have small : i ≤ X := Nat.le_of_lt_succ (mem_range.mp hi)
    have e := ZMod.val_natCast_of_lt (show i < 2*X+1 by omega)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,e.symm ▸ small⟩,e⟩
  · intro z _
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem halfBox_fourier (w : ZMod (2*X+1)) :
    halfBox X w = ∑ h : ZMod (2*X+1), boxWeight X h * stdAddChar (-(h*w)) := by
  have inv := congrFun (dft.symm_apply_apply (halfBox X)) w
  rw [invDFT_apply,smul_eq_mul,Finset.mul_sum] at inv
  refine inv.symm.trans (Fintype.sum_equiv (Equiv.neg _) _ _ ?_)
  intro h
  rw [Equiv.neg_apply,boxWeight,← halfBox_transform,neg_neg,neg_mul,neg_neg,smul_eq_mul]
  ac_rfl

theorem box_cutoff {r s : ℕ} (hr : r ≤ X) (hs : 0 < s) (B : ℕ) :
    (if r*s ≤ B then (1:ℂ) else 0) =
      ∑ h : ZMod (2*X+1), boxWeight X h * boxLeft X h r * boxRight X h B s := by
  let v := X - min X (B/s)
  have sm : r+v < 2*X+1 := by have sm : v ≤ X := Nat.sub_le _ _; omega
  have cmp : r*s ≤ B ↔ r+v ≤ X := by
    rw [← Nat.le_div_iff_mul_le hs]
    unfold v
    omega
  have eq : (if r*s ≤ B then (1:ℂ) else 0) = halfBox X (r+v : ℕ) := by
    simp only [halfBox, ZMod.val_natCast_of_lt sm,cmp]
  rw [eq,halfBox_fourier]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Nat.cast_add,mul_add,neg_add,map_add_eq_mul,mul_assoc]
  rfl

theorem product_window_separation {r s L U : ℕ} (hr : r ≤ X) (hs : 0 < s) (hLU : L ≤ U) :
    (if L < r*s ∧ r*s ≤ U then (1:ℂ) else 0) =
      ∑ h : ZMod (2*X+1), boxWeight X h * boxLeft X h r *
        (boxRight X h U s - boxRight X h L s) := by
  have diff : (if L < r*s ∧ r*s ≤ U then (1:ℂ) else 0) =
      (if r*s ≤ U then (1:ℂ) else 0) - (if r*s ≤ L then (1:ℂ) else 0) := by
    split_ifs <;> simp <;> omega
  rw [diff,box_cutoff hr hs U,box_cutoff hr hs L,← Finset.sum_sub_distrib]
  simp only [mul_sub]

end
end Erdos287.Scheme15Repair
