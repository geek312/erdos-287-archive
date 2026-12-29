import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The arithmetic of the two dispersion phases

The first lemmas use integer Bézout witnesses and cleared denominators.
They do not require the frequency t to be a unit, or s to be coprime
to v₁ v₂. The final lemmas concern real logarithmic length exponents.
-/

namespace Erdos287.Scheme8

/-- Type I. A common inverse is an inverse for both records. The
numerator identity does not require r₁ and r₂ to be coprime. -/
theorem common_inverse (a L r₁ r₂ z h₁ h₂ : ℤ)
    (hz : L*r₁*r₂ ∣ a*z-1) :
    (L*r₁ ∣ a*z-1) ∧ (L*r₂ ∣ a*z-1) ∧
    h₁*z*r₂ - h₂*z*r₁ = (h₁*r₂-h₂*r₁)*z := by
  obtain ⟨k,hk⟩ := hz
  exact ⟨⟨r₂*k,by rw [hk]; ring⟩,⟨r₁*k,by rw [hk]; ring⟩,by ring⟩

/-- Type II. Here b is the common auxiliary target, z is inverse to
q g v₁ n₂ modulo v₂ n₁, and y is inverse to g v₁ v₂ s n₁ modulo q.
The last equality is the phase formula after multiplication by D_* n₁. -/
theorem simultaneous_phase (A b q g v₁ v₂ s t n₁ n₂ z z' y : ℤ)
    (diff : n₁-n₂ = s*t) (div : q*g ∣ t)
    (inv : q*g*v₁*n₂*z - v₂*n₁*z' = 1)
    (aux : q ∣ g*v₁*v₂*s*n₁*y - 1) :
    let c := g*v₁*v₂*s
    let m := A*(q*g*v₁*z - v₂*z') + (b-A)*c*y
    (s*g*v₁ ∣ m*n₁-A) ∧ (s*g*v₂ ∣ m*n₂-A) ∧
    (q ∣ m*n₁-b) ∧ (q ∣ m*n₂-b) ∧
    m*n₁ = A + A*t*z*(q*g*v₁*s) + (b-A)*c*y*n₁ := by
  intro c m
  obtain ⟨k,hk⟩ := div
  obtain ⟨l,hl⟩ := aux
  have eq : m*n₁ = A + A*t*z*(q*g*v₁*s) + (b-A)*c*y*n₁ := by
    dsimp [m,c]
    linear_combination A * inv + A*q*g*v₁*z * diff
  have common : m*n₁-b = q * (A*t*z*g*v₁*s + (b-A)*l) := by
    rw [eq]
    dsimp [c]
    linear_combination (b-A) * hl
  refine ⟨⟨A*t*z*q + (b-A)*v₂*y*n₁,?_⟩, ⟨A*z'*q*k + (b-A)*v₁*y*n₂,?_⟩,
    ⟨_,common⟩, ⟨A*t*z*g*v₁*s + (b-A)*l - m*s*g*k,?_⟩, eq⟩
  · rw [eq]
    dsimp [c]
    ring
  · dsimp [m,c]
    linear_combination A * inv + A*v₂*z' * diff + A*v₂*z'*s * hk
  · linear_combination common - m * diff - m*s * hk

/-- Opening the second square produces the determinant shown here.
The last assertion justifies moving the second spectral index from
one to two, using the oddness of the inverse argument. -/
theorem second_inverse (c u n n' z h h' : ℤ)
    (hz : c ∣ u*n*n'*z - 1) (odd : ∃ k : ℤ, u*n*n' = 2*k+1) :
    (c ∣ u*n*(n'*z) - 1) ∧ (c ∣ u*n'*(n*z) - 1) ∧
    h*(n'*z) - h'*(n*z) = (h*n'-h'*n)*z ∧
    ∃ Z : ℤ, (2*c ∣ u*n*n'*Z - 1) ∧ (c ∣ Z-z) := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨j,hj⟩ := odd
  refine ⟨⟨k,by rw [← hk]; ring⟩,⟨k,by rw [← hk]; ring⟩,by ring, z-c*k,⟨-j*k,?_⟩,
    ⟨-k,by ring⟩⟩
  linear_combination hk - c*k * hj

/-- The exceptional term in Lichtman (1.9), expressed in logarithms.
In this range W' + UV' and C + DU have exponents u+v and d+u. -/
theorem spectral_exponent (u v w c d θ : ℝ) (hw : w ≤ u+v) (hc : c ≤ d+u) :
    c+v+2*θ*(c+d+u/2) + (1-θ)*max w (u+v) + (1-2*θ)*max c (d+u)
       = c+d+2*u+2*v + θ*(2*c-2*u-v) := by
  rw [max_eq_right hw, max_eq_right hc]
  ring

/-- A comparison at the upper endpoint of the Type I strip. -/
theorem critical_corner :
    let θ : ℝ := 3/1000000
    let ξ : ℝ := 5455/10000
    let m : ℝ := 302398/1000000
    let s := m-1/20000
    let ρ := ξ-s
    let E := 8*θ+4*ρ+s-1-m
    let G := 2*ξ-2*θ-4*ρ
    E + (1/2)*G = 31775/1000000 ∧ E + (7/32)*G = -24337/16000000 := by
  norm_num

end Erdos287.Scheme8
