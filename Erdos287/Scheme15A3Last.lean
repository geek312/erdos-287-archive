import Erdos287.Scheme15A3Window

/-! Certificates in the archived JSON order. -/
namespace Erdos287.Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def w18 : Witness :=
  ⟨69535,77721,3863,11,18,26006,13003,8669,42494,21247,69535,13907,145⟩

theorem w18_ready : Ready w18 := by decide +kernel
theorem w18_exclude {M : ℕ} (l : 69535 ≤ M) (u : M ≤ 77721) : ¬ ExceptionalMax M :=
  exclude w18 w18_ready l u

def w19 : Witness :=
  ⟨51196,69534,3413,12,15,23378,11689,7793,40955,8191,51196,12799,113⟩

theorem w19_ready : Ready w19 := by decide +kernel
theorem w19_exclude {M : ℕ} (l : 51196 ≤ M) (u : M ≤ 69534) : ¬ ExceptionalMax M :=
  exclude w19 w19_ready l u

def w20 : Witness :=
  ⟨45615,51195,3041,11,15,17078,8539,5693,33452,8363,45614,22807,151⟩

theorem w20_ready : Ready w20 := by decide +kernel
theorem w20_exclude {M : ℕ} (l : 45615 ≤ M) (u : M ≤ 51195) : ¬ ExceptionalMax M :=
  exclude w20 w20_ready l u

def w21 : Witness :=
  ⟨35824,45614,2239,14,16,15242,7621,5081,31345,6269,35823,11941,109⟩

theorem w21_ready : Ready w21 := by decide +kernel
theorem w21_exclude {M : ℕ} (l : 35824 ≤ M) (u : M ≤ 45614) : ¬ ExceptionalMax M :=
  exclude w21 w21_ready l u

def w22 : Witness :=
  ⟨32599,35823,1811,10,18,12021,4007,6011,18111,6037,32599,4657,77⟩

theorem w22_ready : Ready w22 := by decide +kernel
theorem w22_exclude {M : ℕ} (l : 32599 ≤ M) (u : M ≤ 35823) : ¬ ExceptionalMax M :=
  exclude w22 w22_ready l u

def w23 : Witness :=
  ⟨27955,32598,1553,11,18,11013,3671,5507,17084,4271,27955,5591,74⟩

theorem w23_ready : Ready w23 := by decide +kernel
theorem w23_exclude {M : ℕ} (l : 27955 ≤ M) (u : M ≤ 32598) : ¬ ExceptionalMax M :=
  exclude w23 w23_ready l u

def w24 : Witness :=
  ⟨21542,27954,1657,9,13,9326,4663,3109,14914,7457,21542,10771,103⟩

theorem w24_ready : Ready w24 := by decide +kernel
theorem w24_exclude {M : ℕ} (l : 21542 ≤ M) (u : M ≤ 27954) : ¬ ExceptionalMax M :=
  exclude w24 w24_ready l u

def w25 : Witness :=
  ⟨13045,21541,1087,10,12,7233,2411,3617,10869,3623,13045,2609,60⟩

theorem w25_ready : Ready w25 := by decide +kernel
theorem w25_exclude {M : ℕ} (l : 13045 ≤ M) (u : M ≤ 21541) : ¬ ExceptionalMax M :=
  exclude w25 w25_ready l u

end Erdos287.Scheme15A3
