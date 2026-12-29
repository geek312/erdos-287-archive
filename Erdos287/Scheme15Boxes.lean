import Erdos287.Scheme15Lichtman
import Erdos287.Scheme15PolyTable
import Erdos287.Scheme15RoughDefs
import Erdos287.Scheme8Identity
import Erdos287GapTheory.Distribution.BombieriVinogradov

/-! Explicit boundary between finite identities and analytic estimates. -/
namespace Erdos287.Scheme15Spectral
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000
open Scheme13RootReindex Scheme13LabelResidue Scheme13RootSum Scheme13System
open Scheme13Mertens Scheme13VectorWeight Scheme13GroupLabels Scheme13Decompose
open Scheme13ContractedBridge Scheme13FactorApplication Scheme13EndpointAssumption
open Scheme12AuxModel (Sites)
open Scheme14 Scheme15Poly
open scoped Classical

variable {β α t e : ℝ}

def Envelope (β α t e : ℝ) : Prop :=
  ∃ q ξ ρ s : ℝ, Domain β α t q ξ ∧
    ((∃ m γ : ℝ, Cut β ξ ρ s (σ β α t ξ - i α t) ∧
      σ β α t ξ ≤ m ∧ (γ=3 ∨ γ=4 ∧ ξ ≤ m) ∧
      (e=2*q+s-m ∨ e=γ*q+4*ρ+2*s-2 ∨ e=γ*q+4*ρ+s-1-m ∨
       e=γ*q+4*ρ+s-1-m+(7/32)*(2*s-2*ρ) ∨ e=γ*q+2*ρ+s-3*m)) ∨
    (∃ ν h : ℝ, 1-3*σ β α t ξ≤ν ∧ ν≤29/100 ∧ Cut β ξ ρ s (ν-j α t) ∧
      h ≤ max 0 (q+2*ρ+s-1+ν) ∧
      (e=2*q+2*(ν-s)+h-ν ∨ e=5*q+(ν-s)+ν/2+h-ρ ∨ e=9*q/2+(ν-s)+h-ρ/2)))

theorem envelope_le (p : Strip β α t) (w : Envelope β α t e) : e ≤ -t := by
  obtain ⟨q,ξ,ρ,s,d,a|b⟩ := w
  · obtain ⟨m,g,c,l,h,u⟩ := a
    obtain ⟨_,_,_,_,_,l₁,_,l₂,l₃,l₄,l₅⟩ := long_box p q ξ ρ s m g d c l h
    have m₀ := (early p).2.2.2.2.1
    have tp := p.tp
    rcases u with rfl|rfl|rfl|rfl|rfl <;> linarith
  · obtain ⟨ν,h,a,b,c,l,u⟩ := b
    obtain ⟨_,_,_,_,_,_,_,_,f,g,h'⟩ := short_box p q ξ ρ s ν h d a b c l
    rcases u with rfl|rfl|rfl <;> linarith

open ArithmeticFunction hiding log in
def hb (X n : ℕ) : ℝ :=
  let u := Scheme8.truncatedMu ((X:ℝ)^((1:ℝ)/4))
  let z : ArithmeticFunction ℝ := zeta
  ((4*u - 6*u^2*z + 4*u^3*z^2 - u^4*z^3) * ArithmeticFunction.log :
    ArithmeticFunction ℝ) n

theorem hb_eq {X n : ℕ} (l : n ≤ X) : hb X n = ArithmeticFunction.vonMangoldt n := by
  symm
  apply Scheme8.heath_brown_four (by positivity)
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  exact l

variable {ι : Type*}

def expanded (A : ι → ℕ) (i j : ι) (P X : ℕ) (w : ℕ × ℕ) (r : ℕ) : ℝ :=
  if r.Coprime (A i * P) ∧ r.Coprime w.1 then
    (∑ n ∈ Ioc 0 X, if n ≡ 1 [MOD A i * P] ∧ n ≡ w.2 [MOD w.1] ∧
      Scheme13RationalShift.shifted (A i) (A j) r n then hb X n else 0) -
      (X:ℝ)/(((A i * P).totient:ℝ)*(w.1*r).totient)
  else 0

def splitBlock (A : ι → ℕ) (i j : ι) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (b : Bool) (α t : ℝ) :=
  ∑ w ∈ V, g w * ∑ r ∈ Icc 1 ⌊level β X⌋₊,
    if decide ((r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t)) = b then
      f r * expanded A i j P X w r else 0

theorem split_identity (A : ι → ℕ) (i j : ι) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) :
    block A i j P X V g (level β X) f =
      splitBlock A i j P X V g β f true α t + splitBlock A i j P X V g β f false α t := by
  unfold splitBlock block
  rw [←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [←mul_add,←sum_add_distrib]
  refine congrArg (g w * ·) (sum_congr rfl fun r _ => ?_)
  have eq : expanded A i j P X w r = Delta A i j P X w r := by
    unfold expanded Delta
    split
    · congr 1
      exact sum_congr rfl fun n hn => by rw [hb_eq (mem_Ioc.mp hn).2]
    rfl
  rw [eq]
  cases (decide ((r:ℝ)<(X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t))) <;> simp

end
end Erdos287.Scheme15Spectral
