import Erdos287.Scheme16PinDefs

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000


/-- Uniform reserved-site extension for arbitrary admissible endpoints. -/
def Complete (C : ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ M : ℕ in atTop, ∃ R : Finset ℕ, R.card ≤ K*Nat.sqrt M ∧
    (∀ z ∈ R, M+4 ≤ 2*z ∧ z<M ∧ z ∣ Nat.lcmUpto (Nat.sqrt M) ∧ Even z) ∧
    (∀ z ∈ R, ¬ Scheme15Neighbor.huge M (z-1) ∧ ¬ Scheme15Neighbor.huge M (z+1)) ∧
    ∀ A : Finset ℕ, (∀ z ∈ R, Safe M A z) →
      (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M) →
      ((Icc (M/2) M \ A).card:ℝ) ≤ C*log (log M)/log M*M →
      1+2/log M ≤ (mass A:ℝ) → (mass A:ℝ) ≤ 1+103/1000 → Completed M A

end
end Erdos287.Scheme16Greedy
