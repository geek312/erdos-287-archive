import Mathlib

/-! Bernoulli characteristic functions and the half-open frequency interval. -/
namespace Erdos287.Scheme14Fourier
noncomputable section
open Finset

def phase (t : ℝ) : ℂ := Complex.exp (((2:ℝ)*Real.pi*t:ℝ)*Complex.I)

def factor (ρ : ℝ) (u : ℝ) : ℂ := (1-(ρ:ℂ)) + ρ * phase u

variable {D : ℕ} [NeZero D]

def hrep (h : ZMod D) : ℤ :=
  if 2*h.val ≤ D then (h.val:ℤ) else (h.val:ℤ)-D

def coeff (U : Finset ℕ) (ρ : ℝ) (ξ : ℚ) (h : ZMod D) : ℂ :=
  (∏ n ∈ U, factor ρ ((hrep h:ℝ)/n)) * phase (-(hrep h:ℝ)*(ξ:ℝ))

theorem phase_zero : phase 0 = 1 := by simp [phase]

omit [NeZero D] in
theorem hrep_zero : hrep (0 : ZMod D) = 0 := by simp [hrep]

theorem hrep_bounds (h : ZMod D) : -(D:ℤ) < 2*hrep h ∧ 2*hrep h ≤ D := by
  have hp := NeZero.pos D
  have hy := h.val_lt
  unfold hrep
  split <;> omega

theorem hrep_cast (h : ZMod D) : (hrep h : ZMod D) = h := by
  unfold hrep
  split <;> simp

theorem hrep_ne_zero {h : ZMod D} (hh : h ≠ 0) : hrep h ≠ 0 := by
  intro e
  apply hh
  rw [← hrep_cast h,e,Int.cast_zero]

omit [NeZero D] in
theorem coeff_zero (U : Finset ℕ) (ρ : ℝ) (ξ : ℚ) : coeff U ρ ξ (0 : ZMod D) = 1 := by
  simp [coeff,hrep_zero,factor,phase_zero]

end
end Erdos287.Scheme14Fourier
