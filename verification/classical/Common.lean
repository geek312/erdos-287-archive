import Bridge287.Local
import Erdos287.Problem

/-! A finite criterion in the exact statement used by the external
project. All calculations in the finite test use ordinary rational or
natural arithmetic. The full candidate set is never evaluated. -/
namespace Erdos287.FiniteCriterion
open Finset Erdos287GapTheory
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def minCard : ℕ := 971 * 10^1997
def minMax : ℕ := 2247099760 * 10^1991

def candidate (A : Finset ℕ) : Prop :=
  minCard < A.card ∧ (∃ y ∈ A, minMax < y) ∧
  (∀ i ∈ A, 2 ≤ i) ∧ (∑ i ∈ A, (1:ℚ)/i) = 1 ∧
  ∀ i ∈ A, ∀ j ∈ A, ∀ n ∈ Ico i j, n ∈ A ∨ n+1 ∈ A

instance candidateDecidable (A : Finset ℕ) : Decidable (candidate A) := by
  unfold candidate
  infer_instance

def survivors (N : ℕ) := ((Ico 2 N).powerset).filter candidate

variable {N M k : ℕ} {A : Finset ℕ}

theorem candidate_iff : candidate A ↔ IsExceptionalSet A := by
  constructor
  · rintro ⟨_,⟨i,hi,_⟩,two,tot,adj⟩
    exact ⟨⟨i,hi⟩,two,tot,fun n lo hi =>
      adj _ (A.min'_mem _) _ (A.max'_mem _) n (mem_Ico.mpr ⟨lo,hi⟩)⟩
  intro h
  obtain ⟨k,m⟩ := h.certified_cutoffs_2000
  refine ⟨k,⟨_,A.max'_mem h.nonempty,m⟩,h.two_le,h.sum_inv_eq_one,?_⟩
  intro i hi j hj n hn
  exact h.gap_le_two n ((A.min'_le _ hi).trans (mem_Ico.mp hn).1)
    ((mem_Ico.mp hn).2.trans_le (A.le_max' _ hj))

theorem above (tail : StatementFrom N) (u : Exceptional k M) : M < N := by
  obtain ⟨hk,s,hs,first,tot,rfl,gap⟩ := u
  by_contra! bad
  have t := tail k hk s hs first ((sum_reciprocals_rat_iff_real s).mp tot) bad
  have g : 3 ≤ Erdos287GapTheory.max_gap k s := t
  exact (by decide : ¬ 3 ≤ 2) (g.trans gap)

theorem bounds (tail : StatementFrom N) (u : Exceptional k M) :
    minCard < k ∧ minMax < M ∧ M < N ∧ k ≤ M := by
  obtain ⟨k₀,m₀⟩ := ordered_cutoffs_2000 u
  exact ⟨k₀,m₀,above tail u,exceptional_length_le_max u⟩

theorem present (tail : StatementFrom N) : A ∈ survivors N ↔ IsExceptionalSet A := by
  rw [survivors,mem_filter,mem_powerset,candidate_iff]
  refine and_iff_right_of_imp ?_
  intro h i hi
  exact mem_Ico.mpr ⟨h.two_le _ hi,(A.le_max' i hi).trans_lt (above tail h.ordered)⟩

theorem original_iff : OriginalStatement ↔ ∀ A : Finset ℕ, ¬ IsExceptionalSet A := by
  constructor
  · intro yes S h
    obtain ⟨hk,s,hs,first,tot,_,gap⟩ := h.ordered
    have g : 3 ≤ Erdos287GapTheory.max_gap S.card s :=
      yes _ hk s hs first ((sum_reciprocals_rat_iff_real s).mp tot)
    exact (by decide : ¬ 3 ≤ 2) (g.trans gap)
  intro none k hk s hs first tot
  by_contra! bad
  have e : Exceptional k (s ⟨k-1,by omega⟩) :=
    ⟨hk,s,hs,first,(sum_reciprocals_rat_iff_real s).mpr tot,rfl,
      (show Erdos287.max_gap k s ≤ 2 by omega)⟩
  obtain ⟨S,h,_⟩ := exceptional_iff_finset.mp e
  exact none S h

theorem criterion (tail : StatementFrom N) : OriginalStatement ↔ survivors N = ∅ := by
  rw [original_iff]
  constructor
  · intro none
    exact eq_empty_iff_forall_notMem.mpr (fun A ha => none A ((present tail).mp ha))
  · intro hg A h
    have u := (present tail).mpr h
    rw [hg] at u
    exact notMem_empty _ u

theorem finiteness (tail : StatementFrom N) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite ∧
    {n : ℕ | ∃ S : Finset ℕ, IsExceptionalSet S ∧ n ∈ S}.Finite := by
  refine ⟨(Set.finite_Iio N).subset ?_,(Set.finite_Iio N).subset ?_,
    (Set.finite_Iio N).subset ?_⟩
  · rintro M ⟨S,h,rfl⟩
    exact above tail h.ordered
  · rintro k ⟨S,h,rfl⟩
    exact (exceptional_length_le_max h.ordered).trans_lt (above tail h.ordered)
  · rintro n ⟨S,h,hn⟩
    exact (S.le_max' _ hn).trans_lt (above tail h.ordered)

end Erdos287.FiniteCriterion
