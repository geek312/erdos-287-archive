import Erdos287.Scheme15FarIsolation
import Erdos287.Scheme15TrialFive

/-! The fixed pair in the five-row trial gives a uniform family of
disjoint omissions throughout the far ratio range. -/
namespace Erdos287.Scheme15Far
open Scheme9Isolation Scheme12ExplicitFar Scheme15
noncomputable section

theorem far_count (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hX : 2^tower 4389 ≤ X) (hlo : 2*X ≤ Y) (hhi : Y ≤ 104*X) :
    Scheme14.Either (5*Scheme12SparseGrid.m) (factor (5*Scheme12SparseGrid.m)) X Y :=
  far_count_of_trial (fun {_} {_} hF {_} hN => Scheme15Trial.five hF rfl grh hN) hX hlo hhi

end
end Erdos287.Scheme15Far
