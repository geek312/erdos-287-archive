import Erdos287.Scheme14DigitClearing

/-!
Interface to an exact subset of the reserved smooth pool. Only the sum
and membership of the selected subset are used, so any exact subset
construction gives the same endpoint-preserving conclusion.
-/
namespace Erdos287.Scheme14Digit
open Finset Scheme14
noncomputable section
set_option maxHeartbeats 1150000

variable {A₀ A₁ A R P : Finset ℕ} {a M Y : ℕ}

/-- A smooth pool reserved before clearing is still available. -/
theorem pool_kept (kept : ∀ z ∈ A₀, z ∣ Nat.lcmUpto Y → z ∈ A₁)
    (pool : ∀ z ∈ P, Safe M A₀ z ∧ z ∣ Nat.lcmUpto Y) : P ⊆ A₁ :=
  fun z hz => kept z (pool z hz).1.1 (pool z hz).2

/-- Safe deletions preserve endpoints and all the original gap constraints. -/
theorem safe_completion (ha : 2 ≤ a) (lo : a ∈ A₀) (hi : M ∈ A₀)
    (span : A₀ ⊆ Icc a M) (gap : ∀ z : ℕ, a ≤ z → z < M → z ∈ A₀ ∨ z+1 ∈ A₀)
    (sub : A ⊆ A₀) (s : ∀ z ∈ A₀ \ A, Safe M A₀ z) (hm : mass A = 1) :
    ∃ h : IsExceptionalSet A, A.min' h.nonempty = a ∧ A.max' h.nonempty = M := by
  have l : a ∈ A := by
    by_contra bad
    have lt := (mem_Icc.mp (span (s a (mem_sdiff.mpr ⟨lo,bad⟩)).2.1)).1
    omega
  have r : M ∈ A := by
    by_contra bad
    exact (lt_irrefl M) (s M (mem_sdiff.mpr ⟨hi,bad⟩)).2.2.2.2.2
  have ne : A.Nonempty := ⟨a,l⟩
  have e₁ : A.min' ne = a := le_antisymm (A.min'_le _ l)
    (mem_Icc.mp (span (sub (A.min'_mem ne)))).1
  have e₂ : A.max' ne = M := le_antisymm
    (mem_Icc.mp (span (sub (A.max'_mem ne)))).2 (A.le_max' _ r)
  refine ⟨⟨ne,fun z hz => ha.trans (mem_Icc.mp (span (sub hz))).1,?_,?_⟩,e₁,e₂⟩
  · simpa only [mass,one_div] using hm
  · intro z az zm
    by_contra! bad
    have no := no_new s z bad.1 bad.2
    exact (gap z (e₁.symm.trans_le az) (zm.trans_eq e₂)).elim no.1 no.2

/-- Apply the actual exact subset of a reserved pool to the output of
the digit correction, preserving the original minimum and maximum. -/
theorem after_exact_subset (ha : 2 ≤ a) (lo : a ∈ A₀) (hi : M ∈ A₀)
    (span : A₀ ⊆ Icc a M) (gap : ∀ z : ℕ, a ≤ z → z < M → z ∈ A₀ ∨ z+1 ∈ A₀)
    (sub : A₁ ⊆ A₀) (s : ∀ z ∈ A₀ \ A₁, Safe M A₀ z)
    (kept : ∀ z ∈ A₀, z ∣ Nat.lcmUpto Y → z ∈ A₁)
    (pool : ∀ z ∈ P, Safe M A₀ z ∧ z ∣ Nat.lcmUpto Y)
    (r : R ⊆ P) (exact_sum : (∑ n ∈ R, (1:ℚ)/n) = mass A₁ - 1) :
    ∃ h : IsExceptionalSet (A₁ \ R),
      (A₁ \ R).min' h.nonempty = a ∧ (A₁ \ R).max' h.nonempty = M := by
  apply safe_completion ha lo hi span gap (sdiff_subset.trans sub)
  · intro z hz
    obtain ⟨mem,out⟩ := mem_sdiff.mp hz
    by_cases d : z ∈ R
    · exact (pool z (r d)).1
    · exact s z (mem_sdiff.mpr ⟨mem,fun inside => out (mem_sdiff.mpr ⟨inside,d⟩)⟩)
  · have h : mass R = mass A₁ - 1 := by simpa only [mass,one_div] using exact_sum
    have eq : mass (A₁ \ R) = mass A₁ - mass R := sum_sdiff_eq_sub (r.trans (pool_kept kept pool))
    rw [eq,h,sub_sub_cancel]

end
end Erdos287.Scheme14Digit
