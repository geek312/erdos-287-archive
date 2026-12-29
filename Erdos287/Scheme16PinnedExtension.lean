import Erdos287.Scheme16EndpointPins
import Erdos287.Scheme16GreedyComplete

/-! A single set of marked high sites suffices for every permitted lower endpoint. The converse holds even without sparseness or prescribed marks. -/
namespace Erdos287.Scheme16Extension
open Filter Finset Real Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1200000

/-- A solution of the localized high-row tests with the given sparse
omissions can be realized while preserving exactly that high part. -/
theorem variable_endpoint_pinned_completion (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ᶠ M : ℕ in atTop, ∃ P : Finset ℕ, P.card ≤ K*Nat.sqrt M ∧
    P ⊆ high M (M/2+1) ∧ (∀ z ∈ P, ¬ Scheme15Neighbor.huge M z) ∧
    ∀ a : ℕ, 332/1000*(M:ℝ) ≤ a →
      (a:ℝ) ≤ (exp (-1) - (10*C+10)*log (log M)/log M)*M →
    ∀ F : Finset ℕ, Disjoint F P → (F.card:ℝ) ≤ C*log (log M)/log M*M →
      (Feasible M a F ↔ Realized M a F) :=
  extension_from_complete C hC (Scheme16Greedy.greedy_complete C hC)

end
end Erdos287.Scheme16Extension
