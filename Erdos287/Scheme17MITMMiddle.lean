import Erdos287.Scheme16MITMWindow

/-! A five-prime window with separate realizations of the two marks. -/
namespace Erdos287.Scheme17MITM
open Scheme15A3 Scheme16MITM
set_option maxHeartbeats 500000
set_option maxRecDepth 64000

def middle : Witness :=
  ⟨1692429855, 3947667915, 112828657, 14, 15, 1353944037, 451314679, 676972019, 1579601197, 1579601197, 1692429854, 846214927, 39744⟩

theorem middle_verified : Verified middle := by decide +kernel

theorem middle_genuine : Genuine middle :=
  ⟨middle_verified.1, ⟨{14, 17, 18, 19, 21, 23, 24, 27, 30, 32, 34}, by decide +kernel⟩,
   ⟨{15, 17, 18, 19, 20, 23, 24, 27, 28, 32, 34}, by decide +kernel⟩⟩

theorem middle_exclude {M : ℕ} (lo : 1692429855 ≤ M) (hi : M ≤ 3947667915) : ¬ ExceptionalMax M :=
  rule_out middle middle_verified lo hi

end Erdos287.Scheme17MITM
