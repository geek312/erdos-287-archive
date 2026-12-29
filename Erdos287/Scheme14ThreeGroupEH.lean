import Erdos287.Scheme14ThreeGridBound
import Erdos287.Scheme14ThreeAnalytic

/-! The input is the explicit weighted progression estimate with its
own constants and onset. The conclusion is an upper bound on every
exceptional maximum. -/
namespace Erdos287.Scheme14
open Scheme12ExplicitFar (tower)
open Scheme14ThreeAError (ExplicitDistribution)
open Scheme14ThreeGrid (Supply)

theorem three_supply (g : ExplicitDistribution) :
    Supply (2^120) (tower 10000) (tower 40000) :=
  fun _ hp hi hb _ hn => Scheme14ThreeAnalytic.three_pair g rfl hn hp hi hb

theorem three_group_effective_bound_of_EH (g : ExplicitDistribution)
    {M : ℕ} (ex : ExceptionalMax M) : M < 2^(tower 624) := by
  have h := three_group_effective_bound_of_supply (r:=120) (k:=10000) (t:=40000)
    (by decide) (by decide) (by decide) (by decide) (three_supply g) ex
  exact h.trans_eq (congrArg (fun k : ℕ => (2:ℕ)^tower k)
    (show (5*120+23)+1 = 624 by decide))

end Erdos287.Scheme14
