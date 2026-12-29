import Erdos287.Scheme16ResourceBase
import Erdos287.Scheme16CensusMain

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion 
noncomputable section
set_option maxHeartbeats 1600000

theorem dense_mass :
    ∀ᶠ M : ℕ in atTop, 105/1000 ≤ (mass (((Icc (M/2+1) M).filter
      (fun z => Even z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M)))):ℝ) :=
  dense_mass_of_counts Scheme16Census.even_count

end
end Erdos287.Scheme16
