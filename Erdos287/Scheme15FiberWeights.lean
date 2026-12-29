import Erdos287.Scheme15FiberKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The frequency weights have logarithmic mass, uniformly in the endpoints. -/
namespace Erdos287.Scheme15Repair
open Finset ZMod AddChar
noncomputable section

variable {X N : ℕ}

theorem character_unit [NeZero N] (h : ZMod N) : ‖stdAddChar h‖ = 1 :=
  Circle.norm_coe _

theorem character_chord [NeZero N] (h : ZMod N) (small : 2*h.val ≤ N) :
    4*(h.val:ℝ)/N ≤ ‖stdAddChar h - 1‖ := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast (NeZero.pos N)
  have le : 2*(h.val:ℝ)/N ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using
    (show 2*(h.val:ℝ) ≤ N by exact_mod_cast small))
  have lo := Real.le_sin_mul (by positivity) le
  rw [stdAddChar_apply,toCircle_eq_circleExp,Circle.coe_exp,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [show 2*Real.pi*((h.val:ℝ)/N)/2 = Real.pi/2*(2*h.val/N) by ring]
  convert mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 2) using 1
  ring

theorem boxWeight_symmetry (h : ZMod (2*X+1)) :
    ‖boxWeight X (-h)‖ = ‖boxWeight X h‖ := by
  unfold boxWeight
  rw [map_neg_eq_conj,norm_mul,norm_mul]
  simp only [← map_pow,← map_sum, RCLike.norm_conj]

theorem boxWeight_small (h : ZMod (2*X+1)) (small : 2*h.val ≤ 2*X+1) :
    ‖boxWeight X h‖ ≤ ((h.val:ℝ)+1)⁻¹ := by
  let N := 2*X+1
  let S := ∑ j ∈ range (X+1), stdAddChar h ^ j
  have pos : 0 < (N:ℝ) := by unfold N; positivity
  have eq : ‖boxWeight X h‖ = ‖S‖ / (N:ℝ) := by
    unfold boxWeight
    rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  rw [eq]
  by_cases hz : h.val = 0
  · rw [hz, Nat.cast_zero,zero_add,inv_one,div_le_one pos]
    calc
      ‖S‖ ≤ ∑ j ∈ range (X+1), ‖stdAddChar h ^ j‖ := norm_sum_le _ _
      _ = (X+1:ℕ) := by simp [norm_pow]
      _ ≤ (N:ℝ) := by exact_mod_cast (show X+1 ≤ N by unfold N; omega)
  have aux : ‖S‖ * (4*(h.val:ℝ)/N) ≤ 2 := by
    calc
      _ ≤ ‖S‖ * ‖stdAddChar h - 1‖ :=
        mul_le_mul_of_nonneg_left (character_chord h small) (norm_nonneg _)
      _ = ‖stdAddChar h ^ (X+1) - 1‖ := by
        rw [← norm_mul]
        unfold S
        rw [geom_sum_mul]
      _ ≤ ‖stdAddChar h ^ (X+1)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow,character_unit]
  have v : 1 ≤ (h.val:ℝ) := by exact_mod_cast (show 1 ≤ h.val by omega)
  rw [← one_div, div_le_div_iff₀ pos (by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ pos] at aux
  nlinarith [mul_le_mul_of_nonneg_left v (norm_nonneg S)]

theorem boxWeight_pointwise (h : ZMod (2*X+1)) :
    ‖boxWeight X h‖ ≤ ((h.val:ℝ)+1)⁻¹ + (((-h).val:ℝ)+1)⁻¹ := by
  by_cases sm : 2*h.val ≤ 2*X+1
  · exact (boxWeight_small h sm).trans (le_add_of_nonneg_right (by positivity))
  · have nz : h ≠ 0 := fun e => sm (by simp [e])
    let : NeZero h := ⟨nz⟩
    rw [← boxWeight_symmetry h]
    exact (boxWeight_small (-h) (by rw [ZMod.val_neg_of_ne_zero]; omega)).trans
      (le_add_of_nonneg_left (by positivity))

theorem harmonic_residues [NeZero N] :
    (∑ h : ZMod N, ((h.val:ℝ)+1)⁻¹) ≤ 1 + Real.log N := by
  apply le_trans _ (harmonic_le_one_add_log N)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add,Rat.cast_one,Rat.cast_natCast, Nat.cast_add,Nat.cast_one]
  refine le_of_eq (Finset.sum_bij (fun h _ => h.val) ?_ ?_ ?_ ?_)
  · exact fun h _ => mem_range.mpr (ZMod.val_lt h)
  · exact fun _ _ _ _ eq => ZMod.val_injective _ eq
  · exact fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · exact fun _ _ => rfl

theorem boxWeight_sum (X : ℕ) :
    ∑ h : ZMod (2*X+1), ‖boxWeight X h‖ ≤ 2*(1 + Real.log (2*X+1 : ℕ)) := by
  apply le_trans (Finset.sum_le_sum (fun h _ => boxWeight_pointwise h))
  rw [sum_add_distrib, two_mul (1 + Real.log (2*X+1 : ℕ))]
  refine add_le_add (harmonic_residues (N := 2*X+1)) (le_trans ?_ (harmonic_residues (N := 2*X+1)))
  exact le_of_eq (Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl)

end
end Erdos287.Scheme15Repair
