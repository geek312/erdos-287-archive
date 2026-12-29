import Erdos287PrimeTheory.EbadiLocalScale
import Erdos287PrimeTheory.EbadiLocalVariance
import Erdos287.EbadiShiftSingles
namespace Erdos287.EbadiShift
open Finset Real Filter Scheme2 Scheme3 ShiftedParity
open Erdos287PrimeTheory Erdos287PrimeTheory.EbadiLocal Erdos287PrimeTheory.ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

theorem three_fourteenths_of_localized (u : LocalizedInputs (11/14)) : Gains (11/14) :=
  short_shift_transfer (by norm_num) (by norm_num) (supply_of_localized u)

theorem sixth_of_localized (u : LocalizedInputs (5/6)) : Gains (5/6) :=
  short_shift_transfer (by norm_num) (by norm_num) (supply_of_localized u)

theorem two_thirds_of_variance (u : ShortVariance (1/3)) : Gains (1/3) :=
  two_thirds_of_short_shifts (supply_of_variance u)

end
end Erdos287.EbadiShift

