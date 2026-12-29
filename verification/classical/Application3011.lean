import Bridge287.Application
import Ladder287.LongCuts

/-! Combine the extended Lucas certificates and the independent upper
threshold in the same environment. The residual test is specified, never
evaluated. Its input consists of finite sets of positive integers. -/
namespace Erdos287.FiniteCriterion
open Finset Erdos287GapTheory
attribute [local irreducible] ClassicalDI.M0
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 11000

theorem interval3011 {k M : ℕ} (u : Exceptional k M) :
    17292 * 10^3007 < k ∧ 4 * 10^3011 < M ∧ M < ClassicalDI.M0 ∧ k ≤ M := by
  obtain ⟨a,b⟩ := LongPower.ordered u
  exact ⟨a,b,(certified_interval u).2.2⟩

theorem interval_binary {k M : ℕ} (u : Exceptional k M) :
    2^10003 < k ∧ 2^10004 < M ∧ M < ClassicalDI.M0 ∧ k ≤ M := by
  obtain ⟨a,b⟩ := LongPower.ordered_binary u
  exact ⟨a,b,(certified_interval u).2.2⟩

/-- The conclusion of the original real-valued statement at all
parameters outside the surviving interval. -/
theorem exterior3011 {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hf : 1 < s ⟨0,by omega⟩)
    (ht : ∑ i, 1 / (s i : ℝ) = 1)
    (hout : k ≤ 17292 * 10^3007 ∨ s ⟨k-1,by omega⟩ ≤ 4 * 10^3011 ∨
      ClassicalDI.M0 ≤ s ⟨k-1,by omega⟩) :
    3 ≤ Erdos287.max_gap k s := by
  by_contra! small
  have ex : Exceptional k (s ⟨k-1,by omega⟩) :=
    ⟨hk,s,hs,hf,(sum_reciprocals_rat_iff_real s).mpr ht,rfl,
      (show Erdos287.max_gap k s ≤ 2 from Nat.le_of_lt_succ small)⟩
  obtain ⟨a,b,c,_⟩ := interval3011 ex
  exact hout.elim a.not_ge (fun h => h.elim b.not_ge c.not_ge)

def survivors3011 (N : ℕ) : Finset (Finset ℕ) :=
  (survivors N).filter fun A => 17292 * 10^3007 < A.card ∧ ∃ m ∈ A, 4 * 10^3011 < m

theorem membership3011 (A : Finset ℕ) :
    A ∈ survivors3011 ClassicalDI.M0 ↔ IsExceptionalSet A := by
  rw [survivors3011,mem_filter,certified_membership]
  refine and_iff_left_of_imp fun h => ?_
  obtain ⟨hk,hM⟩ := LongPower.cutoff h
  exact ⟨hk,_,A.max'_mem h.nonempty,hM⟩

theorem criterion3011 : OriginalStatement ↔ survivors3011 ClassicalDI.M0 = ∅ := by
  rw [original_iff,eq_empty_iff_forall_notMem]
  exact forall_congr' fun A => not_congr (membership3011 A).symm

end Erdos287.FiniteCriterion
