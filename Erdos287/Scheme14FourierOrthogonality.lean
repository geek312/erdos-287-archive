import Erdos287.Scheme14FourierDefs

/-! Orthogonality detects equality of two rationals in [0,1) with
common denominator D. Their difference has no nonzero integral period. -/
namespace Erdos287.Scheme14Fourier
open Finset
noncomputable section

variable {D : ℕ} [NeZero D] {x y : ℚ} {k : ℤ}

theorem phase_as_char (h : ZMod D) (hk : (D:ℚ)*x = k) :
    phase ((hrep h:ℝ)*(x:ℝ)) = ZMod.stdAddChar (h*(k : ZMod D)) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have eq : (x:ℝ) = (k:ℝ)/D := by
    rw [eq_div_iff dp.ne',mul_comm]
    exact_mod_cast hk
  have id : h*(k : ZMod D) = ((hrep h*k : ℤ) : ZMod D) := by
    rw [Int.cast_mul,hrep_cast]
  rw [id,ZMod.stdAddChar_coe,eq,phase]
  push_cast
  congr 1
  ring

theorem no_wrap (hk : (D:ℚ)*(x-y) = k)
    (x₀ : 0 ≤ x) (x₁ : x < 1) (y₀ : 0 ≤ y) (y₁ : y < 1) :
    (k : ZMod D) = 0 ↔ x = y := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t,ht⟩
    have eq : x-y = (t:ℚ) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne D) : (D:ℚ) ≠ 0)
      rw [hk,ht]
      push_cast
      rfl
    have lo : (-1:ℤ) < t := by exact_mod_cast (show (-1:ℚ) < (t:ℚ) by linarith)
    have hi : t < (1:ℤ) := by exact_mod_cast (show (t:ℚ) < 1 by linarith)
    rw [show t = 0 by omega,Int.cast_zero] at eq
    exact sub_eq_zero.mp eq
  · intro e
    rw [e,sub_self,mul_zero] at hk
    have : k = 0 := by exact_mod_cast hk.symm
    exact this ▸ dvd_zero _

theorem orthogonality (D : ℕ) [NeZero D]
    (x₀ : 0 ≤ x) (x₁ : x < 1) (y₀ : 0 ≤ y) (y₁ : y < 1)
    (integral : ∃ k : ℤ, (D:ℚ)*(x-y) = k) :
    (∑ h : ZMod D, phase ((hrep h:ℝ)*((x-y:ℚ):ℝ))) =
      if x = y then (D:ℂ) else 0 := by
  obtain ⟨k,hk⟩ := integral
  simp_rw [fun h : ZMod D => phase_as_char h hk]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D),
    ZMod.card]
  simp only [no_wrap hk x₀ x₁ y₀ y₁,apply_ite Nat.cast,Nat.cast_zero]

end
end Erdos287.Scheme14Fourier
