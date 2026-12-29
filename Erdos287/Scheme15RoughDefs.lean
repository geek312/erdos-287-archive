import Erdos287.Scheme7Variance

/-! The short coefficients before taking the square. The product of
the intervals is a rectangle. Each tuple contributes once, retaining
the multiplicity of distinct factorizations of the same integer. -/
namespace Erdos287.Scheme15Rough
open Finset Filter Real
open scoped Classical
noncomputable section

structure Factor where
  lo : ℕ
  hi : ℕ
  tag : Fin 3

def rough (X n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, exp ((log X)^((1:ℝ)/4)) < p

/-- Tags 0, 1 and 2 represent the unit weight, Möbius and logarithm. -/
def atom (X r : ℕ) (t : Fin 3) (n : ℕ) : ℂ :=
  if rough X n ∧ n.Coprime r then
    if t = 0 then 1 else if t = 1 then (ArithmeticFunction.moebius n : ℂ)
    else (Real.log n : ℂ)
  else 0

variable {k F h : ℕ} [NeZero F]

def terms (f : Fin k → Factor) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun i => Icc (f i).lo (f i).hi)

def value (z : Fin k → ℕ) : ℕ := ∏ i, z i

def weight (X r : ℕ) (f : Fin k → Factor) (z : Fin k → ℕ) : ℂ :=
  ∏ i, atom X r (f i).tag (z i)

def classes (X r : ℕ) (f : Fin k → Factor) (a : (ZMod F)ˣ) (u : (ZMod h)ˣ) : ℂ :=
  ∑ z ∈ terms f, if (a : ZMod F) = (value z : ZMod F) ∧
    (u : ZMod h) = (value z : ZMod h) then weight X r f z else 0

/-- The coefficients are real. The principal term is subtracted on the
unit group, including composite and nonsquarefree moduli. -/
def covariance (X : ℕ) (f : Fin k → Factor) (r s : ℕ) (a : (ZMod F)ˣ) (h : ℕ) : ℂ :=
  if e : h ≠ 0 then
    letI : NeZero h := ⟨e⟩
    Scheme7.centeredVariance (n:=h) (classes X r f a) (classes X s f a)
  else 0

def average (X : ℕ) (f : Fin k → Factor) (H r s : ℕ) (a : (ZMod F)ˣ) (C : ℕ) : ℝ :=
  ∑ h ∈ (Icc 1 H).filter (fun h => h.Coprime F),
    (h.divisors.card:ℝ)^C * ‖covariance X f r s a h‖

def Admissible (δ : ℝ) (X : ℕ) (f : Fin k → Factor) (V : ℝ) (H r s : ℕ) : Prop :=
  k ≤ 8 ∧ (∀ i, 1 ≤ (f i).lo ∧ (f i).lo ≤ (f i).hi ∧ (f i).hi ≤ X) ∧
    (∏ i, ((f i).hi:ℝ)) ≤ V ∧ V ≤ X ∧ H*(X:ℝ)^δ ≤ V ∧
    1 ≤ r ∧ r ≤ X ∧ 1 ≤ s ∧ s ≤ X

def Bound (F : ℕ) [NeZero F] (δ : ℝ) (A C : ℕ) (B : ℝ) (X : ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Factor) (V : ℝ) (H r s : ℕ) (a : (ZMod F)ˣ),
    Admissible δ X f V H r s →
      average X f H r s a C ≤ B * V^2 / (1 + log X)^A

/-- The short-variable covariance estimate in the Type II zero term.
V may be taken to be the product of the upper ends of the intervals. -/
def RoughShortTwistVariance : Prop :=
  ∀ (F : ℕ) [NeZero F] (δ : ℝ), 0 < δ → δ < 1 → ∀ A C : ℕ,
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, Bound F δ A C B X

end
end Erdos287.Scheme15Rough
