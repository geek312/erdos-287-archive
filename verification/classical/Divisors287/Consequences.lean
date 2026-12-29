import Divisors287.Defects

namespace Erdos287.Denominator
open Finset ClassicalDI
noncomputable section
set_option maxHeartbeats 1000000

/-- A uniform lower bound on the number of disjoint pairs, with both
members a bounded multiple of a prime. The cofactor may vary with M. -/
def supply (N D k : ℕ) (c : ℝ) : Prop := ∀ M : ℕ, N ≤ M →
  D^2 ≤ M ∧ ∃ b Z, family D M b Z ∧ Z.Nonempty ∧
    c * M ≤ Z.card * loss M ^ order k

variable {N D k M : ℕ} {c : ℝ} {S : Finset ℕ}

theorem alternatives (h : supply N D k c) (hM : N ≤ M) (hm : 1 ≤ M)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) :
    0 < (missed M S).card + 2*(large D M S).card ∧
    c * M ≤ ((missed M S).card + 2*((large D M S).card:ℝ)) * loss M ^ order k := by
  obtain ⟨_,b,Z,hz,hne,hi⟩ := h _ hM
  have hg := charge hz hS
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  exact ⟨(card_pos.mpr hne).trans_le hg,
    hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg)
      (pow_nonneg (loss_pos hm').le _))⟩

theorem force (h : supply N D k c) (hM : N ≤ M) (hm : 100000 ≤ M) (hs : dense S M) :
    (large D M S).Nonempty ∧
    c * M ≤ 2 * ((large D M S).card:ℝ) * loss M ^ order k ∧
    c * M * Real.log M ≤ 4 * Real.log (mass S).den * loss M ^ order k := by
  have hm' : 1 ≤ M := by omega
  have hmr : (1:ℝ) ≤ M := by exact_mod_cast hm'
  obtain ⟨a,b⟩ := alternatives h hM hm' hs.2.1
  rw [no_defects hm hs, card_empty,zero_add] at a
  rw [no_defects hm hs, card_empty,Nat.cast_zero,zero_add] at b
  have hd : 0 < D := by
    obtain ⟨_,_,_,f,_⟩ := h M hM
    exact f.1.trans f.2.1
  have lg := log_den (S:=S) (h _ hM).1 hm' hd
  refine ⟨card_pos.mp (by omega),b,?_⟩
  linarith only [mul_le_mul_of_nonneg_right b (Real.log_nonneg hmr),
    mul_le_mul_of_nonneg_right lg (pow_nonneg (loss_pos hmr).le (order k))]

theorem nonintegral (h : supply N D k c) (hM : N ≤ M) (hm : 100000 ≤ M)
    (hs : dense S M) : 1 < (mass S).den := by
  obtain ⟨p,hp⟩ := (force h hM hm hs).1
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  exact prime.one_lt.trans_le (Nat.le_of_dvd (mass S).den_pos dvd)

theorem fixed_value (h : supply N D k c) (hM : N ≤ M) (hm : 100000 ≤ M)
    (hs : dense S M) : M < D * (mass S).den := by
  obtain ⟨p,hp⟩ := (force h hM hm hs).1
  have hd := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1
  exact (mem_filter.mp hp).2.trans_le (Nat.mul_le_mul_left D
    (Nat.le_of_dvd (mass S).den_pos hd))

theorem finite_rational (h : supply N D k c) (hn : 100000 ≤ N) (r : ℚ) :
    {S : Finset ℕ | mass S = r ∧ ∃ M, dense S M}.Finite := by
  apply ((range (max N (D*r.den))).powerset).finite_toSet.subset
  rintro S ⟨eq,M,hS⟩
  refine mem_powerset.mpr fun n a => mem_range.mpr ((hS.2.1 _ a).2.trans_lt ?_)
  by_cases hm : N ≤ M
  · have z := fixed_value h hm (hn.trans hm) hS
    rw [eq] at z
    exact z.trans_le (le_max_right _ _)
  · exact (lt_of_not_ge hm).trans_le (le_max_left _ _)

end
end Erdos287.Denominator
