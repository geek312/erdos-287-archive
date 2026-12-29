import Erdos287.Scheme15FiberPair
import Erdos287.Scheme15FiberSquare

/-! Exact Type I and Type II arithmetic preceding the spectral estimates.
The lifted Type I identity is proved before extending the sum over c. -/
namespace Erdos287.Scheme15Repair

theorem lift_inv {a m r P : ℕ} [NeZero m] [NeZero P]
    (e : P = m*r) (unit : Nat.Coprime a P) :
    (r:ℤ)*invNum a m ≡ (r:ℤ)*invNum a P [ZMOD (P:ℤ)] := by
  have h := lower_inv (show m ∣ P by rw [e]; exact dvd_mul_right _ _)
    (show Nat.Coprime (a*1) P by simpa using unit)
  rw [mul_one,Nat.cast_one,one_mul] at h
  have he : (P:ℤ) = (r:ℤ)*m := by exact_mod_cast e.trans (Nat.mul_comm _ _)
  exact he.symm ▸ (Int.ModEq.mul_left' (c := (r:ℤ)) h)

theorem common_determinant (r₁ r₂ f : ℕ) (χ y₁ y₂ h₁ h₂ : ℤ)
    (a : h₁ = χ*r₁+f*y₁) (b : h₂ = χ*r₂+f*y₂) :
    h₁*r₂ - h₂*r₁ = f*(y₁*r₂ - y₂*r₁) := by
  rw [a,b]
  ring

/-- Clear the two fractions with common denominator l² r₁ r₂ c.
The common class disappears, and the remaining determinant carries
the doubled index even when a = B e₀ n and B e₀ = 1. -/
theorem typeI_paired_phase (l r₁ r₂ c a f : ℕ)
    [NeZero l] [NeZero r₁] [NeZero r₂] [NeZero c]
    (A χ y₁ y₂ h₁ h₂ : ℤ)
    (hfirst : h₁ = χ*r₁+f*y₁) (hsecond : h₂ = χ*r₂+f*y₂)
    (odd : Odd (l^2*r₁*r₂*c)) (unit : Nat.Coprime (a*f) (l^2*r₁*r₂*c)) :
    let P := l^2*r₁*r₂*c
    A*h₁*r₂*invNum (a*f) (l^2*r₁*c) - A*h₂*r₁*invNum (a*f) (l^2*r₂*c) ≡
      2*A*(y₁*r₂ - y₂*r₁)*invNum (2*a) P [ZMOD (P:ℤ)] := by
  intro P
  have first := lift_inv (show P = l^2*r₁*c*r₂ by unfold P; ring) unit
  have second := lift_inv (show P = l^2*r₂*c*r₁ by unfold P; ring) unit
  have cancel := (lower_inv (dvd_refl P) unit).symm
  have twice := lower_inv (dvd_refl P) (show Nat.Coprime (a*2) P from
    (Nat.coprime_mul_iff_left.mp unit).1.mul_left (Nat.coprime_two_left.mpr odd))
  rw [mul_comm a 2] at twice
  have eq := common_determinant r₁ r₂ f χ y₁ y₂ h₁ h₂ hfirst hsecond
  rw [mul_assoc (A*h₁), mul_assoc (A*h₂)]
  apply ((first.mul_left (A*h₁)).sub (second.mul_left (A*h₂))).trans
  have phase := (cancel.trans twice).mul_left (A*(y₁*r₂-y₂*r₁))
  convert phase using 1
  · rw [show A*h₁*(r₂*invNum (a*f) P) - A*h₂*(r₁*invNum (a*f) P) =
        A*(h₁*r₂-h₂*r₁)*invNum (a*f) P by ring,eq]
    ring
  · ring

end Erdos287.Scheme15Repair
