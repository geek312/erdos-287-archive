import Erdos287.Scheme16MITMWindow

/-! Finite two-mark exclusion certificates. -/
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

def v00 : Witness :=
  ⟨490932656, 1000000000, 30683291, 14, 16, 366000098, 183000049, 122000033, 429566073, 143188691, 490932655, 98186531, 13527⟩

theorem v00_verified : Verified v00 := by decide +kernel

theorem v00_genuine : Genuine v00 :=
  ⟨v00_verified.1, ⟨{12, 13, 14, 15, 19, 20, 22, 23, 26, 27, 28, 30, 32}, by decide +kernel⟩,
   ⟨{13, 16, 18, 22, 23, 25, 27, 28, 29, 30, 32}, by decide +kernel⟩⟩

theorem v00_exclude {M : ℕ} (l : 490932656 ≤ M) (u : M ≤ 1000000000) : ¬ ExceptionalMax M :=
  rule_out v00 v00_verified l u

def v01 : Witness :=
  ⟨335649784, 490932655, 15983323, 20, 21, 179681702, 89840851, 59893901, 319666461, 106555487, 335649784, 41956223, 10322⟩

theorem v01_verified : Verified v01 := by decide +kernel

theorem v01_genuine : Genuine v01 :=
  ⟨v01_verified.1, ⟨{14, 15, 18, 19, 20, 22, 23, 25, 26, 27}, by decide +kernel⟩,
   ⟨{14, 18, 19, 21, 22, 23, 25, 26, 27, 28, 30}, by decide +kernel⟩⟩

theorem v01_exclude {M : ℕ} (l : 335649784 ≤ M) (u : M ≤ 490932655) : ¬ ExceptionalMax M :=
  rule_out v01 v01_verified l u

def v02 : Witness :=
  ⟨181709392, 335649783, 11356837, 13, 16, 122847926, 61423963, 40949309, 147638882, 73819441, 181709391, 60569797, 8591⟩

theorem v02_verified : Verified v02 := by decide +kernel

theorem v02_genuine : Genuine v02 :=
  ⟨v02_verified.1, ⟨{12, 13, 15, 18, 19, 20, 21, 22, 23, 28, 29}, by decide +kernel⟩,
   ⟨{11, 14, 16, 17, 22, 24, 26, 28, 29}, by decide +kernel⟩⟩

theorem v02_exclude {M : ℕ} (l : 181709392 ≤ M) (u : M ≤ 335649783) : ¬ ExceptionalMax M :=
  rule_out v02 v02_verified l u

end Erdos287.Scheme16MITM
