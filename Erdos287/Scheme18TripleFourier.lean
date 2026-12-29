import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

namespace Erdos287.Scheme18Triple
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
variable {q : ℕ} [NeZero q]

def hat (f : ZMod q → ℂ) (r : ZMod q) := ∑ x, f x * ZMod.stdAddChar (-(r*x))

def kl (a b : ZMod q) := ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a*(↑x:ZMod q) + b*(↑(x⁻¹):ZMod q))

theorem orthogonal (a : ZMod q) :
    ∑ r, ZMod.stdAddChar (r*a) = if a = 0 then (q:ℂ) else 0 := by
  rw [AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  split <;> simp

theorem invert_hat (f : ZMod q → ℂ) (x : ZMod q) :
    ∑ r, hat f r * ZMod.stdAddChar (r*x) = (q:ℂ) * f x := by
  unfold hat
  simp_rw [sum_mul,mul_assoc,←AddChar.map_add_eq_mul,neg_add_eq_sub,←mul_sub]
  rw [sum_comm]
  simp_rw [←mul_sum,orthogonal,sub_eq_zero]
  simp [mul_comm]

theorem two_factor_completion (g h : ZMod q → ℂ) (b : ZMod q) :
    (q:ℂ)^2 * (∑ x : (ZMod q)ˣ, g x * h (b*(↑(x⁻¹):ZMod q))) =
      ∑ r, ∑ s, hat g r * hat h s * kl r (s*b) := by
  unfold kl
  simp_rw [mul_sum]
  conv_rhs =>
    arg 2
    ext r
    rw [sum_comm]
  rw [sum_comm (s:=univ (α:=ZMod q)) (t:=univ (α:=(ZMod q)ˣ))]
  apply sum_congr rfl
  intro x _
  rw [show (q:ℂ)^2*(g x*h (b*(↑(x⁻¹):ZMod q))) =
      ((q:ℂ)*g x) * ((q:ℂ)*h (b*(↑(x⁻¹):ZMod q))) by ring,←invert_hat,←invert_hat,sum_mul]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [AddChar.map_add_eq_mul,mul_assoc s]
  ring

def triple (f g h : ZMod q → ℂ) (a : ZMod q) :=
  ∑ u : (ZMod q)ˣ, f u * ∑ v : (ZMod q)ˣ, g v * h (a*(↑(u⁻¹):ZMod q)*(↑(v⁻¹):ZMod q))

theorem triple_completion (f g h : ZMod q → ℂ) (a : ZMod q) :
    (q:ℂ)^2 * triple f g h a =
      ∑ u : (ZMod q)ˣ, f u * ∑ r, ∑ s, hat g r * hat h s *
        kl r (s*(a*(↑(u⁻¹):ZMod q))) := by
  unfold triple
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm,two_factor_completion]

end
end Erdos287.Scheme18Triple
