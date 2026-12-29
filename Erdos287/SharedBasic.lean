import Mathlib
import Erdos287GapTheory.Combinatorics.Arithmetic

namespace Erdos287

/-- A unit-fraction representation with all successive gaps at most two. -/
structure IsExceptionalSet (A : Finset ℕ) : Prop where
  nonempty : A.Nonempty
  two_le : ∀ a ∈ A, 2 ≤ a
  sum_inv_eq_one : (∑ a ∈ A, (1 : ℚ) / a) = 1
  gap_le_two : ∀ m : ℕ, A.min' nonempty ≤ m → m < A.max' nonempty → m ∈ A ∨ m + 1 ∈ A

def ExceptionalMax (M : ℕ) : Prop :=
  ∃ A : Finset ℕ, ∃ h : IsExceptionalSet A, A.max' h.nonempty = M

def ExceptionalArity (k : ℕ) : Prop :=
  ∃ A : Finset ℕ, IsExceptionalSet A ∧ A.card = k

def lcmUpTo (C : ℕ) : ℕ :=
  (List.range C).foldl (fun acc i => Nat.lcm acc (i + 1)) 1

def BThreshold (C : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 C, lcmUpTo C / j

private theorem lcmUpTo_eq (C : ℕ) : lcmUpTo C = Nat.lcmUpto C := by
  induction C with
  | zero => simp [lcmUpTo, Nat.lcmUpto]
  | succ C ih =>
    have hs : Finset.Icc 1 (C+1) = insert (C+1) (Finset.Icc 1 C) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    change (List.range (C+1)).foldl _ 1 = _
    rw [List.range_succ, List.foldl_append]
    change Nat.lcm (lcmUpTo C) (C+1) = _
    rw [ih]
    change Nat.lcm (Nat.lcmUpto C) (C+1) = (Finset.Icc 1 (C+1)).lcm id
    rw [hs, Finset.lcm_insert]
    exact Nat.lcm_comm _ _

theorem dvd_lcmUpTo {j C : ℕ} (hj : 1 ≤ j) (hC : j ≤ C) :
    j ∣ lcmUpTo C ∧ 0 < lcmUpTo C := by
  rw [lcmUpTo_eq]
  exact ⟨Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj, hC⟩), Nat.lcmUpto_pos C⟩

-- The shared interface specifies a positive cofactor range. The proof also works at C = 0.
set_option linter.unusedVariables false in
/-- Clearing the reciprocal sum at a prime excludes every supported multiple. -/
theorem prime_multiple_excluded
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p C : ℕ} (hp : Nat.Prime p) (hC : 1 ≤ C)
    (hM : A.max' hA.nonempty < (C + 1) * p)
    (hB : BThreshold C < p) :
    ∀ a ∈ A, ¬ (p ∣ a) := by
  apply Erdos287GapTheory.forbiddenPrime_of_quotient_le (M := A.max' hA.nonempty) (K := C) hp
  · intro n hn
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (hA.two_le n hn), A.le_max' n hn⟩
  · simpa only [one_div] using hA.sum_inv_eq_one
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr hM)
  · simpa only [BThreshold, lcmUpTo_eq, Erdos287GapTheory.B] using hB

private theorem secant_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc a b, ((a : ℚ) + b - m)) ≤ ((b : ℚ)^2 - (a : ℚ)^2)/2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hs : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hout : b+1 ∉ Finset.Ioc a b := by simp
    rw [hs, Finset.sum_insert hout]
    push_cast
    have shift (m : ℕ) : (a : ℚ) + (b+1) - m = (a+b-m)+1 := by ring
    simp_rw [shift]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hab]
    linarith

/-- Sum the rational secant majorant of the reciprocal on a single block. -/
theorem harmonic_block_bound
    {a b p q : ℕ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) (hpq : p ≤ q)
    (hratio : p * b ≤ q * a) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℚ) / m) ≤ ((q : ℚ)^2 - (p : ℚ)^2)/(2*p*q) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast ha.trans_le hab
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast hp.trans_le hpq
  have ratio : (p : ℚ)*b ≤ q*a := by exact_mod_cast hratio
  calc
    _ ≤ ∑ m ∈ Finset.Ioc a b, ((a : ℚ)+b-m)/(a*b) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hm
      have hl' : (a : ℚ) ≤ m := by exact_mod_cast hl.le
      have hr' : (m : ℚ) ≤ b := by exact_mod_cast hr
      apply (div_le_div_iff₀ (ha'.trans_le hl') (mul_pos ha' hb')).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hr')]
    _ ≤ (((b : ℚ)^2-a^2)/2)/(a*b) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (secant_sum a b hab) (mul_pos ha' hb').le
    _ ≤ _ := by
      rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr ratio)
        (show 0 ≤ (p : ℚ)*a+q*b by positivity)]

end Erdos287
