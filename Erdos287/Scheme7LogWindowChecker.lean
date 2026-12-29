import Erdos287.Scheme4LogWindowExclusion
import Erdos287.Scheme5GroupedConstellation

/-!
# An interval certificate from a forced shifted cofactor

An upper bound on the cofactor quotient suffices throughout the interval.
In the subset test the forced cofactor must occur, and a bound for the
elementary symmetric numerator discards all sets of size at most t.
-/

namespace Erdos287.Scheme7
open Finset Scheme4

def cleanShift (C L r k t : ℕ) : Prop :=
  BThreshold C < r ∨
    (t * C^(t-1) < r ∧ ∀ S ∈ (Icc L C).powerset,
      k ∈ S → t+1 ≤ S.card → ¬ r ∣ cofactorNumerator C S)

instance (C L r k t : ℕ) : Decidable (cleanShift C L r k t) := by
  unfold cleanShift
  infer_instance

private theorem min_mul_eight {A : Finset ℕ} (hA : IsExceptionalSet A) :
    A.max' hA.nonempty < 8 * A.min' hA.nonempty := by
  have expBound : Real.exp 2 < 8 := by
    have e : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    linarith [mul_self_lt_mul_self (Real.exp_pos 1).le e]
  have h := (Scheme3.min_transcendental_sandwich hA).1
  have up := mul_le_mul_of_nonneg_right expBound.le
    (Nat.cast_nonneg (α := ℝ) (A.min' hA.nonempty))
  exact_mod_cast (show (A.max' hA.nonempty : ℝ) < 8 * (A.min' hA.nonempty : ℝ) by
    linarith only [h, up])

/-- The same witness excludes every integer M in the closed block. -/
theorem chainBlock {lo hi M q j r k Q C L t : ℕ}
    (hm : lo ≤ M) (hn : M ≤ hi) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (bounds : 36790*hi ≤ 100000*(j*q-1) ∧ j*q < lo ∧ hi < (Q+1)*q ∧
      BThreshold Q < q ∧ hi < (C+1)*r ∧ 8*((L-1)*r) ≤ lo ∧
      (k*r = j*q-1 ∨ k*r = j*q+1))
    (ok : cleanShift C L r k t) : ¬ ExceptionalMax M := by
  rintro ⟨A, hA, rfl⟩
  obtain ⟨left, right, topQ, smallQ, topC, lower, shift⟩ := bounds
  have lt : A.min' hA.nonempty < j*q := by
    have := Scheme5.min_bound_36790 hA
    omega
  have neighbors := neighbors_of_excluded_multiple hA hq (hn.trans_lt topQ)
    smallQ lt (right.trans_le hm)
  have forced : k ∈ cofactorSet A r := by
    apply (mem_cofactorSet hr.pos).mpr
    rcases shift with h | h
    · exact h.symm ▸ neighbors.1
    · exact h.symm ▸ neighbors.2
  have pos : ∀ a ∈ A, 0 < a := fun a ha => lt_of_lt_of_le (by decide) (hA.two_le a ha)
  have cap : A.max' hA.nonempty / r ≤ C :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr.pos).mpr (hn.trans_lt topC))
  have sub : cofactorSet A r ⊆ Icc 1 C :=
    (cofactorSet_subset (fun a ha => ⟨pos a ha, A.le_max' _ ha⟩) hr.pos).trans
      (Icc_subset_Icc le_rfl cap)
  have dvd := prime_dvd_cofactorNumerator pos hA.sum_inv_eq_one hr sub
  rcases ok with small | ⟨test, good⟩
  · obtain ⟨hpos, hle⟩ := cofactorNumerator_bounds ⟨k, forced⟩ sub
    exact (hle.trans_lt small).not_ge (Nat.le_of_dvd hpos dvd)
  · have cofs : cofactorSet A r ⊆ Icc L C := by
      have low : (L-1)*r < A.min' hA.nonempty := by
        have := min_mul_eight hA
        omega
      intro i hi'
      have := Nat.lt_of_mul_lt_mul_right
        (low.trans_le (A.min'_le _ ((mem_cofactorSet hr.pos).mp hi')))
      exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp (sub hi')).2⟩
    rcases cofactorSet_empty_or_card_gt hA hr (hn.trans_lt topC) test with h | h
    · exact (nonempty_iff_ne_empty.mp ⟨k, forced⟩) h
    · exact good _ (mem_powerset.mpr cofs) forced h dvd

end Erdos287.Scheme7
