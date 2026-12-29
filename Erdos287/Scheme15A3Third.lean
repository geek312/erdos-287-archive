import Erdos287.Scheme15A3Window

/-! Certificates in the archived JSON order. -/
namespace Erdos287.Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def w05 : Witness :=
  ⟨12204052,14126913,435859,15,28,4709108,1177277,1569703,6537884,1634471,12204051,4068017,2016⟩

theorem w05_ready : Ready w05 := by decide +kernel
theorem w05_exclude {M : ℕ} (l : 12204052 ≤ M) (u : M ≤ 14126913) : ¬ ExceptionalMax M :=
  exclude w05 w05_ready l u

def w06 : Witness :=
  ⟨5547315,12204051,369821,14,15,4069203,1356401,1017301,5177495,1035499,5547314,2773657,1665⟩

theorem w06_ready : Ready w06 := by decide +kernel
theorem w06_exclude {M : ℕ} (l : 5547315 ≤ M) (u : M ≤ 12204051) : ¬ ExceptionalMax M :=
  exclude w06 w06_ready l u

def w07 : Witness :=
  ⟨3707603,5547314,195137,16,19,1849227,616409,462307,3122193,1040731,3707602,1853801,1361⟩

theorem w07_ready : Ready w07 := by decide +kernel
theorem w07_exclude {M : ℕ} (l : 3707603 ≤ M) (u : M ≤ 5547314) : ¬ ExceptionalMax M :=
  exclude w07 w07_ready l u

def w08 : Witness :=
  ⟨2272086,3707602,126227,15,18,1235901,411967,617951,1893404,473351,2272085,454417,786⟩

theorem w08_ready : Ready w08 := by decide +kernel
theorem w08_exclude {M : ℕ} (l : 2272086 ≤ M) (u : M ≤ 3707602) : ¬ ExceptionalMax M :=
  exclude w08 w08_ready l u

def w09 : Witness :=
  ⟨1315569,2272085,82223,11,16,757388,189347,252463,904454,452227,1315569,438523,672⟩

theorem w09_ready : Ready w09 := by decide +kernel
theorem w09_exclude {M : ℕ} (l : 1315569 ≤ M) (u : M ≤ 2272085) : ¬ ExceptionalMax M :=
  exclude w09 w09_ready l u

end Erdos287.Scheme15A3
