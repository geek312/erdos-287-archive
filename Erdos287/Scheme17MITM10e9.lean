import Erdos287.Scheme16MITMWindows
import Erdos287.Scheme17MITMHigh
import Erdos287.Scheme17MITMMiddle
import Erdos287.Scheme17MITMJoint

/-! Two five-prime windows and a seven-prime coupled window extend
the independent cofactor chain to ten billion. -/
namespace Erdos287.Scheme17MITM
open Finset Scheme15A3
set_option maxHeartbeats 500000
set_option maxRecDepth 64000

def newLabels := labels high ++ labels middle ++ codes joint

def allLabels := (Scheme15A3.chain ++ Scheme16MITM.witnesses).flatMap labels ++ newLabels

/-- There is no pair of the prescribed shape, even across different
certificates and across the three stages of the construction. -/
theorem no_pair_across_windows :
    allLabels.length = 187 ∧ allLabels.Nodup ∧
      ∀ p ∈ allLabels, ∀ q ∈ allLabels, p ≠ 2*q-1 := by decide +kernel

theorem three_window_chain : ∀ M ∈ Icc 907514498 10000000000, ¬ ExceptionalMax M := by
  intro M hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  by_cases top : 3947667916 ≤ M
  · exact high_exclude top hi
  by_cases mid : 1692429855 ≤ M
  · exact middle_exclude mid (Nat.le_of_lt_succ (lt_of_not_ge top))
  exact joint_exclude lo (Nat.le_of_lt_succ (lt_of_not_ge mid))

theorem a3_mitm_chain_13045_10000000000 :
    ∀ M ∈ Finset.Icc 13045 10000000000, ¬ ExceptionalMax M := by
  intro M hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  by_cases prev : M ≤ 1000000000
  · exact Scheme16MITM.a3_mitm_extended_chain M (mem_Icc.mpr ⟨lo,prev⟩)
  exact three_window_chain M (mem_Icc.mpr ⟨by omega,hi⟩)

end Erdos287.Scheme17MITM
