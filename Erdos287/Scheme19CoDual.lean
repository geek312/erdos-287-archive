import Erdos287.Scheme19CoFamilies
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


variable {M B r l b q : ℕ} {S : Finset ℕ}

/-- Either a short list of inclusions or a short list of exclusions
determines a numerator, hence belongs to the same exceptional set. -/
theorem co_outside_sizes (prime : q.Prime) (high : M.sqrt < q)
    (lower : 1 ≤ l) (upper : b ≤ B) (sub : S ⊆ Icc l b) (ne : S.Nonempty)
    (dv : q ∣ cofactorNumerator b S) (out : q ∉ coExceptions M B r) :
    r < S.card ∧ r < (Icc l b \ S).card := by
  obtain ⟨j,hj⟩ := ne
  have le := (mem_Icc.mp (sub hj)).1.trans (mem_Icc.mp (sub hj)).2
  have base : Icc l b ⊆ Icc 1 B := Icc_subset_Icc lower upper
  have u : q ∈ highDivisors M (cofactorNumerator b S) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dv,
      (cofactorNumerator_bounds ⟨j,hj⟩
        (sub.trans (Icc_subset_Icc lower le_rfl))).1.ne'⟩,high⟩
  have bad (T : Finset ℕ) (s : T ⊆ Icc l b) (c : T.card ≤ r)
      (k : q ∈ dualFactors M l b T) : False :=
    out (mem_biUnion.mpr ⟨l,mem_Icc.mpr ⟨lower,le.trans upper⟩,
      mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨lower.trans le,upper⟩,
        mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (s.trans base),c⟩,k⟩⟩⟩)
  constructor
  · apply lt_of_not_ge
    intro c
    apply bad S sub c
    rw [dualFactors,inter_eq_right.mpr sub]
    exact mem_union_left _ u
  · apply lt_of_not_ge
    intro c
    apply bad _ sdiff_subset c
    rw [dualFactors,Finset.sdiff_sdiff_eq_self sub]
    exact mem_union_right _ u

end
end Erdos287.Scheme19Row
