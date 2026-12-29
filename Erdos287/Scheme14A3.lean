import Erdos287.Scheme10HighRowBridge

/-! The omission of 6926 and 6927 removes cofactor 7 from the 953-row.
The two higher edges then activate marks 9 and 12, which are incompatible. -/
namespace Erdos287.Scheme14A3
open Finset Scheme4 Scheme9Paths Scheme10HighRow

def labels : Finset ℕ := {3463,2309,4289,2287,953}

theorem prime_labels : (∀ p ∈ labels, p.Prime) ∧
    (∀ p ∈ labels, ∀ q ∈ labels, p ≠ 2*q-1) := by
  constructor
  · intro p hp
    simp only [labels,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

/-- If cofactor 7 is retained, simultaneous activation is arithmetically possible.
With cutoff 8, each mark still occurs separately in a divisible pattern whose
largest cofactor is available even at the lower endpoint 18107. -/
theorem patterns953 :
    18107/953 = 19 ∧ 20000/953 = 20 ∧
    ({7,8,9,10,11,12} : Finset ℕ) ⊆ Icc 7 19 ∧
    953 ∣ cofactorNumerator 20 {7,8,9,10,11,12} ∧
    ({9,10,11,19} : Finset ℕ) ⊆ Icc 8 19 ∧
    953 ∣ cofactorNumerator 20 {9,10,11,19} ∧
    ({8,10,11,12,13,14,16,18,19} : Finset ℕ) ⊆ Icc 8 19 ∧
    953 ∣ cofactorNumerator 20 {8,10,11,12,13,14,16,18,19} := by
  decide +kernel

/- There are 11 unmarked sites, hence 2048 residual subsets. -/
set_option maxRecDepth 48000 in
theorem row953 :
    ∀ S ∈ (((Icc 8 20 : Finset ℕ).erase 9).erase 12).powerset,
      ¬ 953 ∣ cofactorNumerator 20 (insert 9 (insert 12 S)) := by
  decide +kernel

theorem endpoint_tests : RowForbids 20000 3463 2 2 ∧ RowForbids 20000 2309 3 3 ∧
    RowForbids 20000 4289 2 2 ∧ RowForbids 20000 2287 5 5 := by
  decide +kernel

theorem missing {A : Finset ℕ} (h : IsExceptionalSet A) (hi : A.max' h.nonempty ≤ 20000) :
    6926 ∉ A ∧ 6927 ∉ A ∧ 8578 ∉ A ∧ 11435 ∉ A := by
  have b : ∀ a ∈ A, 0 < a ∧ a ≤ 20000 :=
    fun a ha => ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha), (A.le_max' _ ha).trans hi⟩
  have skip {p i : ℕ} (hp : p ∈ labels) (t : RowForbids 20000 p i i) : i*p ∉ A :=
    fun hit => row_excludes b h.sum_inv_eq_one (prime_labels.1 p hp) t hit hit
  obtain ⟨a,c,d,e⟩ := endpoint_tests
  exact ⟨skip (by decide) a,skip (by decide) c,skip (by decide) d,skip (by decide) e⟩

theorem force_row {A : Finset ℕ} (h : IsExceptionalSet A)
    (lo : 11436 ≤ A.max' h.nonempty) (hi : A.max' h.nonempty ≤ 20000) :
    6926 < A.min' h.nonempty ∧ cofactorSet A 953 ⊆ Icc 8 20 ∧ 9*953 ∈ A ∧ 12*953 ∈ A := by
  obtain ⟨a,b,c,d⟩ := missing h hi
  have first : 6926 < A.min' h.nonempty := by
    by_contra! bad
    exact (h.gap_le_two 6926 bad (by omega)).elim a b
  have low : A.min' h.nonempty ≤ 8577 := by
    have v := (lt_div_iff₀' (Real.exp_pos 1)).mpr (Scheme3.min_transcendental_sandwich h).2
    have q := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ A.max' h.nonempty)
      (by norm_num : (0:ℝ)<5/2) (show (5/2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    have r : (A.max' h.nonempty : ℝ) ≤ 20000 := by exact_mod_cast hi
    exact_mod_cast (show (A.min' h.nonempty : ℝ) ≤ 8577 by linarith)
  refine ⟨first,?_,(h.gap_le_two 8577 low (by omega)).resolve_right c,
    (h.gap_le_two 11435 (by omega) (by omega)).resolve_left d⟩
  intro j hj
  have hit := (mem_cofactorSet (by decide : 0 < 953)).mp hj
  have l := A.min'_le _ hit
  have u := (A.le_max' _ hit).trans hi
  exact mem_Icc.mpr (by omega)

theorem path_exclusion {M : ℕ} (lo : 11436 ≤ M) (hi : M ≤ 20000) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  obtain ⟨_,sub,left,right⟩ := force_row h lo hi
  -- This index encodes only the cutoff 8 in highRow. The subset was proved above.
  have eq : highRow 20500 20000 953 = Icc 8 20 := by decide +kernel
  have test : highForbids 20500 20000 953 9 12 := by
    rw [highForbids,eq]
    exact row953
  exact highRow_excludes h (prime_labels.1 _ (by decide)) hi
    (by rw [eq]; exact sub) test left right

theorem exclude_18107_20000 {M : ℕ} (lo : 18107 ≤ M) (hi : M ≤ 20000) :
    ¬ ExceptionalMax M :=
  path_exclusion (by omega) hi

end Erdos287.Scheme14A3
