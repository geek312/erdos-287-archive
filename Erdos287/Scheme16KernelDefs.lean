import Erdos287.Scheme15Boxes

/-! Scale data for a Type I packet. The slack z allows all fixed dyadic factors. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

def gamma (ξ m : ℝ) : ℝ := if ξ ≤ m then 4 else 3

def exponent (q ξ ρ s m : ℝ) : ℝ :=
  let a := gamma ξ m*q+4*ρ+s-1-m
  max a (max (a+(7/32)*(2*s-2*ρ)) (gamma ξ m*q+2*ρ+s-3*m))

def prefactor (X q ρ s m : ℝ) : ℝ := X^(2*(q-1+m-2*ρ-s))

def cost (X A R q ξ ρ s m z : ℝ) : ℝ :=
  24*A^2*(1+log R)^8 * X^(exponent q ξ ρ s m + 18*z)

structure TypeIBox (β α t X : ℝ) (P : Packet) (R H Q : ℕ) where
  q : ℝ
  ξ : ℝ
  ρ : ℝ
  s : ℝ
  m : ℝ
  z : ℝ
  xp : 1 ≤ X
  slack : 0 ≤ z
  two : 2 ≤ X^z
  dom : Domain β α t q ξ
  cut : Cut β ξ ρ s (σ β α t ξ - i α t)
  len : σ β α t ξ ≤ m
  rp : 0 < R
  hp : 0 < H
  qp : 0 < Q
  rhi : (R:ℝ) ≤ X^(ρ+z)
  hlo : X^(q+ξ-m-z) ≤ (H:ℝ)
  hhi : (H:ℝ) ≤ X^(q+ξ-m+z)
  qlo : X^(q-z) ≤ (Q:ℝ)
  c : P.C ≤ X^(s+z)
  d : P.D ≤ X^(1-m+z)
  u : P.U ≤ X^z
  v : P.V ≤ X^(2*ρ+z)
  w : P.W ≤ X^(2*ρ+s-m+z)

variable {β α t X A : ℝ} {P : Packet} {R H Q : ℕ} {a : ℕ → ℝ}

theorem envelope (b : TypeIBox β α t X P R H Q) :
    Envelope β α t (exponent b.q b.ξ b.ρ b.s b.m) := by
  have br : gamma b.ξ b.m = 3 ∨ gamma b.ξ b.m = 4 ∧ b.ξ ≤ b.m := by
    unfold gamma
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    exact Or.inl rfl
  refine ⟨b.q,b.ξ,b.ρ,b.s,b.dom,Or.inl ⟨b.m,gamma b.ξ b.m,b.cut,b.len,br,?_⟩⟩
  let a := gamma b.ξ b.m*b.q+4*b.ρ+b.s-1-b.m
  let u := a+(7/32)*(2*b.s-2*b.ρ)
  let v := gamma b.ξ b.m*b.q+2*b.ρ+b.s-3*b.m
  refine Or.inr (Or.inr ?_)
  rcases max_choice a (max u v) with h|h
  · exact Or.inl h
  exact Or.inr ((max_choice u v).imp h.trans h.trans)

end
end Erdos287.Scheme16Kernel
