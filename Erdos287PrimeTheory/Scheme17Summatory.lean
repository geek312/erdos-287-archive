import Erdos287PrimeTheory.Scheme17MovingInputs

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Only the classical logarithmic savings for the ordinary Mertens function. -/
def SummatoryMobiusPolylog : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 1 ≤ Y →
    |∑ n ∈ Icc 1 Y, (μ n:ℝ)| * (1+log Y)^B ≤ C*Y

end
end Erdos287PrimeTheory.Fusion
