import Erdos287.Scheme15A3Window

/-! Certificates in the archived JSON order. -/
namespace Erdos287.Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def w10 : Witness :=
  ⟨757906,1315568,50527,14,15,438818,219409,146273,707379,235793,757906,378953,615⟩

theorem w10_ready : Ready w10 := by decide +kernel
theorem w10_exclude {M : ℕ} (l : 757906 ≤ M) (u : M ≤ 1315568) : ¬ ExceptionalMax M :=
  exclude w10 w10_ready l u

def w11 : Witness :=
  ⟨379718,757905,29209,11,13,252717,84239,126359,321298,160649,379718,189859,435⟩

theorem w11_ready : Ready w11 := by decide +kernel
theorem w11_exclude {M : ℕ} (l : 379718 ≤ M) (u : M ≤ 757905) : ¬ ExceptionalMax M :=
  exclude w11 w11_ready l u

def w12 : Witness :=
  ⟨266835,379717,17789,9,15,126626,63313,42209,160102,80051,266834,133417,365⟩

theorem w12_ready : Ready w12 := by decide +kernel
theorem w12_exclude {M : ℕ} (l : 266835 ≤ M) (u : M ≤ 379717) : ¬ ExceptionalMax M :=
  exclude w12 w12_ready l u

def w13 : Witness :=
  ⟨240892,266834,11471,10,21,89013,29671,44507,114711,38237,240892,60223,245⟩

theorem w13_ready : Ready w13 := by decide +kernel
theorem w13_exclude {M : ℕ} (l : 240892 ≤ M) (u : M ≤ 266834) : ¬ ExceptionalMax M :=
  exclude w13 w13_ready l u

def w14 : Witness :=
  ⟨160203,240891,11443,13,14,80462,40231,26821,148758,24793,160203,53401,231⟩

theorem w14_ready : Ready w14 := by decide +kernel
theorem w14_exclude {M : ℕ} (l : 160203 ≤ M) (u : M ≤ 240891) : ¬ ExceptionalMax M :=
  exclude w14 w14_ready l u

def w15 : Witness :=
  ⟨97762,160202,6983,12,14,53421,17807,26711,83795,16759,97761,32587,180⟩

theorem w15_ready : Ready w15 := by decide +kernel
theorem w15_exclude {M : ℕ} (l : 97762 ≤ M) (u : M ≤ 160202) : ¬ ExceptionalMax M :=
  exclude w15 w15_ready l u

def w16 : Witness :=
  ⟨83429,97761,4391,11,19,32601,10867,16301,48302,24151,83428,20857,155⟩

theorem w16_ready : Ready w16 := by decide +kernel
theorem w16_exclude {M : ℕ} (l : 83429 ≤ M) (u : M ≤ 97761) : ¬ ExceptionalMax M :=
  exclude w16 w16_ready l u

def w17 : Witness :=
  ⟨77722,83428,3701,19,21,27842,13921,9281,70318,35159,77722,38861,197⟩

theorem w17_ready : Ready w17 := by decide +kernel
theorem w17_exclude {M : ℕ} (l : 77722 ≤ M) (u : M ≤ 83428) : ¬ ExceptionalMax M :=
  exclude w17 w17_ready l u

end Erdos287.Scheme15A3
