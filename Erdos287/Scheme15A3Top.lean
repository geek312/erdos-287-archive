import Erdos287.Scheme15A3Window

/-! Certificates in the archived JSON order. -/
namespace Erdos287.Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def w00 : Witness :=
  ⟨30726807,50000000,1396673,16,22,16666772,4166693,5555591,22346769,7448923,30726807,10242269,3200⟩

theorem w00_ready : Ready w00 := by decide +kernel
theorem w00_exclude {M : ℕ} (l : 30726807 ≤ M) (u : M ≤ 50000000) : ¬ ExceptionalMax M :=
  exclude w00 w00_ready l u

def w01 : Witness :=
  ⟨27215179,30726806,877909,16,31,10242321,3414107,5121161,14046545,2809309,27215178,4535863,2262⟩

theorem w01_ready : Ready w01 := by decide +kernel
theorem w01_exclude {M : ℕ} (l : 27215179 ≤ M) (u : M ≤ 30726806) : ¬ ExceptionalMax M :=
  exclude w01 w01_ready l u

end Erdos287.Scheme15A3
