import Erdos287.Scheme16PinRows

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme16Pin
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

/-- Sites reserved independently of every prescribed omission and of
the left endpoint. First clear digits above the scaled threshold. Then,
after any further adjustment on that grid, realize the last rational sum. -/
def Reserve (C M : ℕ) : Prop :=
  ∃ R : Finset ℕ, R.card ≤ C*Nat.sqrt M ∧
    (∀ z ∈ R, M+4 ≤ 2*z ∧ z<M ∧ z ∣ Nat.lcmUpto (Nat.sqrt M) ∧ Even z) ∧
    (∀ z ∈ R, ¬ Scheme15Neighbor.huge M (z-1) ∧ ¬ Scheme15Neighbor.huge M (z+1)) ∧
    ∃ d N : ℕ, Nat.sqrt M ≤ d ∧ d ≤ 10*Nat.sqrt M ∧ M/d = N ∧
    ∀ A : Finset ℕ, (∀ z ∈ R, Safe M A z) →
      (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M) →
      ∃ D ⊆ R, (mass (A \ D)).den ∣ Nat.lcmUpto (cut N) ∧
        ∀ q : ℚ, q.den ∣ Nat.lcmUpto (cut N) → κ N ≤ (d:ℝ)*q → (d:ℝ)*q ≤ 8*κ N →
          ∃ S ⊆ R \ D, mass S = q

end
end Erdos287.Scheme16Pin

