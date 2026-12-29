import Erdos287.EbadiShiftResults
import Erdos287PrimeTheory.EbadiLocalCramer

namespace Erdos287.EbadiShift
open Erdos287PrimeTheory.EbadiLocal

theorem two_thirds_of_cramer (h : CramerInputs (1/3)) : Gains (1/3) :=
  two_thirds_of_short_shifts (third_of_cramer h)

theorem three_fourteenths_of_cramer (h : CramerInputs (1/3)) : Gains (11/14) :=
  gains_mono (two_thirds_of_cramer h) (by norm_num)

end Erdos287.EbadiShift
