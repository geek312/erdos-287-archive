import Erdos287.Scheme17MITMWindow

/-! The adjoining sites 22p and 21u transfer the obstruction between rows.
Every proper subset of the marked sites in either row is feasible. -/
namespace Erdos287.Scheme17MITM
open Finset
set_option maxHeartbeats 500000
set_option maxRecDepth 64000

def joint : Coupled :=
  ⟨907514498, 1692429854, 39375629, 18, 20, 22, 622685585, 124537117, 103780931, 708761323, 708761323, 787512581, 787512581, 41250659, 21, 22, 907514497, 907514497, 30124⟩

theorem joint_frame : Frame joint := by decide +kernel

theorem joint_triple : test 39375629 622685585 1692429854 {18,20,22} = true := by decide +kernel

theorem joint_pair : test 41250659 622685585 1692429854 {21,22} = true := by decide +kernel

theorem joint_checked : Checked joint := ⟨joint_frame,joint_triple,joint_pair⟩

theorem joint_triple_minimal : Minimal 39375629 622685585 1692429854 {18,20,22} := by
  apply minimal_of_missing (by decide) joint_triple
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact ⟨{20, 21, 22, 23, 24, 30, 32, 34, 35, 37, 39, 41, 42}, by decide +kernel⟩
  · exact ⟨{18, 21, 22, 23, 24, 32, 34, 35, 36, 37, 39, 41, 42}, by decide +kernel⟩
  · exact ⟨{17, 18, 19, 20, 21, 26, 28, 30, 35, 37, 38, 40, 42}, by decide +kernel⟩

theorem joint_pair_minimal : Minimal 41250659 622685585 1692429854 {21,22} := by
  apply minimal_of_missing (by decide) joint_pair
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact ⟨{17, 22, 23, 25, 26, 34, 35, 36, 37, 38, 39}, by decide +kernel⟩
  · exact ⟨{18, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40, 41}, by decide +kernel⟩

theorem joint_exclude {M : ℕ} (lo : 907514498 ≤ M) (hi : M ≤ 1692429854) : ¬ ExceptionalMax M :=
  checked_exclude joint joint_checked lo hi

end Erdos287.Scheme17MITM
