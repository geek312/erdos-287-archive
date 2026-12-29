import Erdos287.Scheme15A3Window

/-! Certificates in the archived JSON order. -/
namespace Erdos287.Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def w02 : Witness :=
  ⟨22341447,27215178,827461,18,27,9071785,1814357,4535893,14894299,2127757,22341446,11170723,3342⟩

theorem w02_ready : Ready w02 := by decide +kernel
theorem w02_exclude {M : ℕ} (l : 22341447 ≤ M) (u : M ≤ 27215178) : ¬ ExceptionalMax M :=
  exclude w02 w02_ready l u

def w03 : Witness :=
  ⟨17206094,22341446,748091,11,23,7447233,2482411,3723617,8229002,4114501,17206094,8603047,2933⟩

theorem w03_ready : Ready w03 := by decide +kernel
theorem w03_exclude {M : ℕ} (l : 17206094 ≤ M) (u : M ≤ 22341446) : ¬ ExceptionalMax M :=
  exclude w03 w03_ready l u

def w04 : Witness :=
  ⟨14126914,17206093,523219,15,27,5735661,1911887,2867831,7848284,1962071,14126914,7063457,2657⟩

theorem w04_ready : Ready w04 := by decide +kernel
theorem w04_exclude {M : ℕ} (l : 14126914 ≤ M) (u : M ≤ 17206093) : ¬ ExceptionalMax M :=
  exclude w04 w04_ready l u

end Erdos287.Scheme15A3
