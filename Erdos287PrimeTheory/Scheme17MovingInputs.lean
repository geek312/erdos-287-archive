import Erdos287PrimeTheory.EbadiVertical
import Erdos287.Scheme16DivHarmonic

/-! The two uniform estimates for moving intervals and short coprime sums. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

def movingError (c : ℝ) (N d l u : ℕ) :=
  (∑ m ∈ Ioc l u with d ∣ m, rhoPlus c N m) -
    ((u:ℝ)-l)/(Nat.totient d * log N)

/-- The endpoint may depend on every outer divisor, with the same error bound. -/
def MovingIntervals (c : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ d ∈ moduli θ N, ∀ l u : ℕ, l ≤ u → u ≤ N →
      |movingError c N d l u| * d * log N ^ B ≤ N

def coprimeMain (U t : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 U with a.Coprime (2*t), (μ a:ℝ)/Nat.totient a

/-- Uniform over the outer factor t and independent of the shell boundaries. -/
def MovingCoprime (U : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc 1 N,
    |coprimeMain (U N) t| * log N ^ B ≤ 1

end
end Erdos287PrimeTheory.Fusion
