import Erdos287.Scheme14Count

/-!
Arithmetic for descending the chain of least common multiples. The
multiplier D at a prime-power step is prime to p. At any other step
the denominator bound already holds at the previous level.
-/
namespace Erdos287.Scheme14Digit
open Finset Scheme14
noncomputable section
set_option maxHeartbeats 900000

variable {n p b j L : ℕ} {x : ℚ}

theorem member_lcm (hj : 1 ≤ j) (le : j ≤ n) : j ∣ Nat.lcmUpto n :=
  dvd_lcm (mem_Icc.mpr ⟨hj,le⟩)

theorem mono_lcm (h : j ≤ n) : Nat.lcmUpto j ∣ Nat.lcmUpto n := by
  apply Finset.lcm_dvd
  intro a e
  obtain ⟨ha,le⟩ := mem_Icc.mp e
  exact member_lcm ha (le.trans h)

theorem higher_power (hp : p.Prime) (lt : n < p^(b+1)) :
    ¬ p^(b+1) ∣ Nat.lcmUpto n := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero n),Nat.factorization_lcmUpto n hp]
  by_cases z : n = 0
  · simp [z]
  intro bad
  exact lt.not_ge ((pow_le_pow_right₀ hp.one_le bad).trans (Nat.pow_log_le_self p z))

theorem unchanged (h : ¬ ∃ p b : ℕ, p.Prime ∧ n+1 = p^(b+1)) :
    Nat.lcmUpto (n+1) ∣ Nat.lcmUpto n := by
  apply Finset.lcm_dvd
  intro j e
  obtain ⟨hj,le⟩ := mem_Icc.mp e
  rcases le.eq_or_lt with rfl|small
  · apply (Nat.factorization_prime_le_iff_dvd (Nat.succ_ne_zero _) (Nat.lcmUpto_ne_zero n)).mp
    intro p hp
    change (n+1).factorization p ≤ _
    rw [Nat.factorization_lcmUpto n hp]
    cases f : (n+1).factorization p with
    | zero => exact Nat.zero_le _
    | succ b =>
      have d : p^(b+1) ∣ n+1 := by rw [← f]; exact Nat.ordProj_dvd _ _
      have lt := (Nat.le_of_dvd (Nat.succ_pos n) d).lt_of_ne
        (fun eq => h ⟨p,b,hp,eq.symm⟩)
      exact Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_lt_succ lt)
  · exact member_lcm hj (Nat.le_of_lt_succ small)

/-- At step t = p^(b+1), write the lower modulus as p^b D. Multiplying
it by p gives a common denominator for every term up to t. -/
theorem multiplier (hp : p.Prime) (e : n+1 = p^(b+1)) :
    ∃ D : ℕ, Nat.lcmUpto n = p^b * D ∧ ¬ p ∣ D ∧
      Nat.lcmUpto (n+1) ∣ p * Nat.lcmUpto n ∧ p * Nat.lcmUpto n = (n+1)*D := by
  have v : p^b < n+1 := by
    rw [e]
    exact pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _)
  obtain ⟨D,eq⟩ := member_lcm (Nat.pow_pos hp.pos) (Nat.le_of_lt_succ v)
  have w : p * Nat.lcmUpto n = (n+1)*D := by rw [eq,e,pow_succ',mul_assoc]
  refine ⟨D,eq,?_,?_,w⟩
  · intro d
    apply higher_power hp (show n < p^(b+1) by omega)
    rw [eq,pow_succ]
    exact Nat.mul_dvd_mul_left _ d
  · apply Finset.lcm_dvd
    intro a ha
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    rcases u.eq_or_lt with rfl|small
    · rw [w]; exact dvd_mul_right _ _
    · exact (member_lcm l (Nat.le_of_lt_succ small)).trans (dvd_mul_left _ _)

/-- Divisibility of the reduced denominator is equivalent to the existence
of an integral numerator with the prescribed positive denominator. -/
theorem grid (hl : 0 < L) : x.den ∣ L ↔ ∃ m : ℤ, (L:ℚ)*x = m := by
  constructor
  · rintro ⟨k,e⟩
    refine ⟨x.num*k,?_⟩
    rw [e]
    push_cast
    rw [mul_right_comm, mul_comm (x.den:ℚ),Rat.mul_den_eq_num]
  · rintro ⟨m,e⟩
    have f : x = Rat.divInt m L := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),mul_comm]
      exact e
    rw [f]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

end
end Erdos287.Scheme14Digit
