import Erdos287.Scheme16MITMWindow

/-! Finite two-mark exclusion certificates. -/
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

def v03 : Witness :=
  ⟨124714159, 200000000, 7336127, 11, 17, 73200003, 24400001, 18300001, 80697398, 40348699, 124714158, 20785693, 6352⟩

theorem v03_verified : Verified v03 := by decide +kernel

theorem v03_genuine : Genuine v03 :=
  ⟨v03_verified.1, ⟨{10, 11, 13, 14, 15, 23, 24, 25}, by decide +kernel⟩,
   ⟨{12, 17, 19, 20, 22, 23, 26, 27}, by decide +kernel⟩⟩

theorem v03_exclude {M : ℕ} (l : 124714159 ≤ M) (u : M ≤ 200000000) : ¬ ExceptionalMax M :=
  rule_out v03 v03_verified l u

def v04 : Witness :=
  ⟨101970621, 124714158, 5098531, 15, 20, 45645745, 9129149, 22822873, 76477966, 38238983, 101970621, 11330069, 6183⟩

theorem v04_verified : Verified v04 := by decide +kernel

theorem v04_genuine : Genuine v04 :=
  ⟨v04_verified.1, ⟨{9, 12, 13, 15, 18, 19, 21, 22, 23}, by decide +kernel⟩,
   ⟨{9, 10, 13, 18, 19, 20, 21, 22, 23}, by decide +kernel⟩⟩

theorem v04_exclude {M : ℕ} (l : 101970621 ≤ M) (u : M ≤ 124714158) : ¬ ExceptionalMax M :=
  rule_out v04 v04_verified l u

def v05 : Witness :=
  ⟨83377221, 101970620, 4168861, 12, 20, 37321286, 18660643, 12440429, 50026333, 7146619, 83377221, 27792407, 5271⟩

theorem v05_verified : Verified v05 := by decide +kernel

theorem v05_genuine : Genuine v05 :=
  ⟨v05_verified.1, ⟨{9, 11, 12, 14, 15, 16, 17, 18, 19, 22}, by decide +kernel⟩,
   ⟨{9, 10, 11, 14, 16, 17, 18, 19, 20, 22}, by decide +kernel⟩⟩

theorem v05_exclude {M : ℕ} (l : 83377221 ≤ M) (u : M ≤ 101970620) : ¬ ExceptionalMax M :=
  rule_out v05 v05_verified l u

def v06 : Witness :=
  ⟨51374265, 83377220, 3424951, 9, 15, 30516158, 15258079, 10172053, 30824558, 15412279, 51374264, 6421783, 3925⟩

theorem v06_verified : Verified v06 := by decide +kernel

theorem v06_genuine : Genuine v06 :=
  ⟨v06_verified.1, ⟨{9, 11, 13, 16, 17, 18, 21, 23}, by decide +kernel⟩,
   ⟨{10, 11, 13, 15, 16, 17, 21, 23}, by decide +kernel⟩⟩

theorem v06_exclude {M : ℕ} (l : 51374265 ≤ M) (u : M ≤ 83377220) : ¬ ExceptionalMax M :=
  rule_out v06 v06_verified l u

def v07 : Witness :=
  ⟨25129285, 51374264, 2094107, 10, 12, 18803012, 4700753, 6267671, 20941071, 6980357, 25129285, 5025857, 2642⟩

theorem v07_verified : Verified v07 := by decide +kernel

theorem v07_genuine : Genuine v07 :=
  ⟨v07_verified.1, ⟨{10, 13, 14, 16, 17, 20, 21, 22}, by decide +kernel⟩,
   ⟨{12, 13, 14, 15, 16, 17, 21, 22}, by decide +kernel⟩⟩

theorem v07_exclude {M : ℕ} (l : 25129285 ≤ M) (u : M ≤ 51374264) : ¬ ExceptionalMax M :=
  rule_out v07 v07_verified l u

end Erdos287.Scheme16MITM
