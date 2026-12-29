import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Doubling the first spectral index leaves the Type I residue
unchanged, including the case in which the original index is one. -/
namespace Erdos287.Scheme15Repair

theorem doubled_support {v c a : ℕ} (hv : Odd v) :
    Nat.Coprime (2*a) (v*c) ↔ Odd c ∧ Nat.Coprime a (v*c) := by
  rw [Nat.coprime_mul_iff_left, Nat.coprime_two_left, Nat.odd_mul, and_iff_right hv]

theorem doubled_inverse {a P : ℕ} (ha : Nat.Coprime a P) :
    2 * ((↑(2*a) : ZMod P)⁻¹) = (↑a : ZMod P)⁻¹ ↔ Odd P := by
  have unit := (ZMod.isUnit_iff_coprime a P).mpr ha
  rw [← unit.mul_right_inj, ZMod.mul_inv_of_unit _ unit, ← mul_assoc,
      mul_comm (a : ZMod P) 2, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
  constructor
  · intro h
    have hc := (ZMod.isUnit_iff_coprime (2*a) P).mp ⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩
    exact Nat.coprime_two_left.mp (Nat.coprime_mul_iff_left.mp hc).1
  · intro odd
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr odd,ha⟩))

/-- The spectral tuple has indices u = 2 B e₀, v = l² r₁ r₂, c and n.
The signed determinant is evaluated before reduction into ZMod (v*c). -/
theorem repaired_typeI_phase_identity (B e₀ n l r₁ r₂ c : ℕ) (A y₁ y₂ : ℤ)
    (hb : 0 < B) (he : 0 < e₀) (ho : Odd (l*r₁*r₂)) :
    let v := l^2*r₁*r₂
    let w : ℤ := A * (y₁*r₂ - y₂*r₁)
    2 ≤ 2*B*e₀ ∧
    (Nat.Coprime (2*B*e₀*n) (v*c) ↔ Odd c ∧ Nat.Coprime (B*e₀*n) (v*c)) ∧
    (Odd c → Nat.Coprime (B*e₀*n) (v*c) →
      ((↑(2*w) : ZMod (v*c)) * (↑(2*B*e₀*n) : ZMod (v*c))⁻¹) =
      (↑w : ZMod (v*c)) * (↑(B*e₀*n) : ZMod (v*c))⁻¹) := by
  intro v w
  have hv : Odd v := by
    rw [show v = l*(l*r₁*r₂) by unfold v; ring]
    exact ((Nat.odd_mul.mp (Nat.odd_mul.mp ho).1).1).mul ho
  have eq : 2*B*e₀*n = 2*(B*e₀*n) := by ring
  rw [eq]
  refine ⟨?_, doubled_support hv, ?_⟩
  · rw [mul_assoc]
    simpa using Nat.mul_le_mul_left 2 (Nat.mul_pos hb he)
  · intro hc ha
    rw [Int.cast_mul, Int.cast_ofNat, mul_comm 2, mul_assoc (↑w : ZMod (v*c)),
       (doubled_inverse ha).mpr (hv.mul hc)]

end Erdos287.Scheme15Repair
