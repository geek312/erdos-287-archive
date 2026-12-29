import Erdos287.Scheme16KernelPacket

/-! Type II box parameters and the off-diagonal part of the envelope. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

def exponentII (q ρ s ν h : ℝ) : ℝ :=
  max (5*q+(ν-s)+ν/2+h-ρ) (9*q/2+(ν-s)+h-ρ/2)

def prefactorII (X q ρ s ν : ℝ) : ℝ := X^(2*(3*q+(ν-s)-2*ρ-3*ν))

def costII (X C V q ρ s ν h z : ℝ) : ℝ :=
  16*C^2*(1+log V)^38 * X^(2*exponentII q ρ s ν h+18*z)

structure TypeIIBox (β α t X : ℝ) (P : Packet) (V H : ℕ) where
  q : ℝ
  ξ : ℝ
  ρ : ℝ
  s : ℝ
  ν : ℝ
  h : ℝ
  z : ℝ
  xp : 1 ≤ X
  slack : 0 ≤ z
  two : 2 ≤ X^z
  dom : Domain β α t q ξ
  low : 1-3*σ β α t ξ ≤ ν
  high : ν ≤ 29/100
  cut : Cut β ξ ρ s (ν - j α t)
  freq : h ≤ max 0 (q+2*ρ+s-1+ν)
  vhi : (V:ℝ) ≤ X^(ν+z)
  hhi : (H:ℝ) ≤ X^(h+z)
  c : P.C ≤ X^(ρ+ν+z)
  d : P.D ≤ X^(ρ+z)
  u : P.U ≤ X^(q+2*ν+z)
  v : P.V ≤ X^z
  w : P.W ≤ X^(2*ν-s+h+z)

variable {β α t X : ℝ} {P : Packet} {V H : ℕ}

theorem envelopeII (b : TypeIIBox β α t X P V H) :
    Envelope β α t (exponentII b.q b.ρ b.s b.ν b.h) := by
  refine ⟨b.q,b.ξ,b.ρ,b.s,b.dom,Or.inr
    ⟨b.ν,b.h,b.low,b.high,b.cut,b.freq,Or.inr ?_⟩⟩
  exact max_choice _ _

theorem diagonalII (b : TypeIIBox β α t X P V H) :
    Envelope β α t (2*b.q+2*(b.ν-b.s)+b.h-b.ν) :=
  ⟨b.q,b.ξ,b.ρ,b.s,b.dom,Or.inr ⟨b.ν,b.h,b.low,b.high,b.cut,b.freq,Or.inl rfl⟩⟩

end
end Erdos287.Scheme16Kernel
