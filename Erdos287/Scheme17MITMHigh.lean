import Erdos287.Scheme16MITMWindow

/-! A five-prime window with separate realizations of the two marks. -/
namespace Erdos287.Scheme17MITM
open Scheme15A3 Scheme16MITM
set_option maxHeartbeats 500000
set_option maxRecDepth 64000

def high : Witness :=
  ⟨3947667916, 10000000000, 263177861, 14, 15, 3421312347, 1140437449, 855328087, 3684490055, 736898011, 3947667916, 986916979, 33770⟩

theorem high_verified : Verified high := by decide +kernel

theorem high_genuine : Genuine high :=
  ⟨high_verified.1, ⟨{14, 19, 21, 24, 26, 27, 30, 31, 33, 35}, by decide +kernel⟩,
   ⟨{15, 19, 20, 24, 26, 27, 28, 31, 33, 35}, by decide +kernel⟩⟩

theorem high_exclude {M : ℕ} (lo : 3947667916 ≤ M) (hi : M ≤ 10000000000) : ¬ ExceptionalMax M :=
  rule_out high high_verified lo hi

end Erdos287.Scheme17MITM
