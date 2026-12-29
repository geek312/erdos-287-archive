import Erdos287.Scheme4ModularSubsets
import Erdos287.Scheme3EnvelopeAndPrimePowers

/-!
# Counting primes across possible cofactor sets

For a fixed cofactor interval, enumerate primes via nonempty subsets and
their numerators over one common denominator. The representation giving
rise to a cofactor set is allowed to vary from prime to prime.
-/

namespace Erdos287.Scheme4

open Finset

/-- The numerator over the common denominator lcm(1,...,C). -/
def cofactorNumerator (C : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ j ∈ S, lcmUpTo C / j

theorem cofactorNumerator_bounds {C : ℕ} {S : Finset ℕ}
    (hne : S.Nonempty) (hS : S ⊆ Icc 1 C) :
    0 < cofactorNumerator C S ∧ cofactorNumerator C S ≤ BThreshold C := by
  constructor
  · apply sum_pos _ hne
    intro i hi
    obtain ⟨lo, hi'⟩ := mem_Icc.mp (hS hi)
    obtain ⟨hd, pos⟩ := dvd_lcmUpTo lo hi'
    exact Nat.div_pos (Nat.le_of_dvd pos hd) lo
  · exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

/-- A positive integer up to M cannot be divisible by two distinct
primes above the square root of M. -/
theorem large_prime_divisor_unique {M n p q : ℕ}
    (hn : 0 < n) (hle : n ≤ M) (hp : p.Prime) (hq : q.Prime)
    (hpp : M < p ^ 2) (hqq : M < q ^ 2) (hdp : p ∣ n) (hdq : q ∣ n) :
    p = q := by
  by_contra hne
  have hd : p * q ∣ n := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hdp hdq
  have hm := (Nat.le_of_dvd hn hd).trans hle
  rw [sq] at hpp hqq
  rcases le_total p q with h | h
  · exact hpp.not_ge ((Nat.mul_le_mul_left p h).trans hm)
  · exact hqq.not_ge ((Nat.mul_le_mul_right q h).trans hm)

/-- Each nonempty subset can account for at most one prime at this level. -/
theorem cofactorNumerator_prime_unique {C P p q : ℕ} {S : Finset ℕ}
    (hB : BThreshold C < P ^ 2) (hne : S.Nonempty) (hS : S ⊆ Icc 1 C)
    (hp : p.Prime) (hq : q.Prime) (hPp : P ≤ p) (hPq : P ≤ q)
    (hdp : p ∣ cofactorNumerator C S) (hdq : q ∣ cofactorNumerator C S) :
    p = q := by
  obtain ⟨pos, le⟩ := cofactorNumerator_bounds hne hS
  exact large_prime_divisor_unique pos le hp hq
    (hB.trans_le (Nat.pow_le_pow_left hPp 2)) (hB.trans_le (Nat.pow_le_pow_left hPq 2)) hdp hdq

/-- Every candidate can be listed without first knowing the representation. -/
def candidatePrimes (C P : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (I.powerset.erase ∅).biUnion fun S =>
    (cofactorNumerator C S).primeFactors.filter (P ≤ ·)

theorem mem_candidatePrimes_iff {C P p : ℕ} {I : Finset ℕ} (hI : I ⊆ Icc 1 C) :
    p ∈ candidatePrimes C P I ↔
      p.Prime ∧ P ≤ p ∧ ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ I ∧ p ∣ cofactorNumerator C S := by
  constructor
  · intro h
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp h
    obtain ⟨ne, sub⟩ := mem_erase.mp hS
    obtain ⟨hm, hlo⟩ := mem_filter.mp hp
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨prime, hlo, S, nonempty_iff_ne_empty.mpr ne, mem_powerset.mp sub, hd⟩
  · rintro ⟨prime, hlo, S, ne, sub, hd⟩
    have pos := (cofactorNumerator_bounds ne (sub.trans hI)).1
    exact mem_biUnion.mpr ⟨S, mem_erase.mpr ⟨ne.ne_empty, mem_powerset.mpr sub⟩,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, hd, pos.ne'⟩, hlo⟩⟩

theorem candidatePrimes_card_le {C P : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Icc 1 C) (hB : BThreshold C < P ^ 2) :
    (candidatePrimes C P I).card ≤ 2 ^ I.card - 1 := by
  unfold candidatePrimes
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _S ∈ I.powerset.erase ∅, 1 := by
      refine sum_le_sum fun S hS => card_le_one.mpr ?_
      intro p hp q hq
      obtain ⟨ne, sub⟩ := mem_erase.mp hS
      obtain ⟨hpf, hPp⟩ := mem_filter.mp hp
      obtain ⟨hqf, hPq⟩ := mem_filter.mp hq
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hpf
      obtain ⟨hq', hd', _⟩ := Nat.mem_primeFactors.mp hqf
      exact cofactorNumerator_prime_unique hB (nonempty_iff_ne_empty.mpr ne)
        ((mem_powerset.mp sub).trans hI) hp' hq' hPp hPq hd hd'
    _ = 2 ^ I.card - 1 := by
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (by simp), card_powerset]

/-- Actual activation forces divisibility of the common-denominator
numerator. No square-root or gap hypothesis is required. -/
theorem prime_dvd_cofactorNumerator {A : Finset ℕ} {C p : ℕ}
    (pos : ∀ a ∈ A, 0 < a) (hsum : (∑ a ∈ A, (1 : ℚ) / a) = 1)
    (hp : p.Prime) (hS : cofactorSet A p ⊆ Icc 1 C) :
    p ∣ cofactorNumerator C (cofactorSet A p) := by
  have hinj : Set.InjOn (fun n => n / p) (↑(A.filter (p ∣ ·)) : Set ℕ) :=
    card_image_iff.mp (card_cofactorSet A p)
  have hL (a : ℕ) (ha : a ∈ A) (hd : p ∣ a) : a / p ∣ lcmUpTo C := by
    have mem : a / p ∈ cofactorSet A p :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hd⟩, rfl⟩
    obtain ⟨lo, hi⟩ := mem_Icc.mp (hS mem)
    exact (dvd_lcmUpTo lo hi).1
  unfold cofactorNumerator cofactorSet
  rw [sum_image hinj]
  simpa only [pow_one] using Erdos287GapTheory.topLayer (S := A) (e := 1) (L := lcmUpTo C)
    hp Nat.zero_lt_one (fun a ha => (pos _ ha).ne')
    (by simpa only [one_div] using hsum) (by simpa only [pow_one] using hL)

/-- The witness A may depend on p, and need not have any gap constraint. -/
theorem activated_primes_card_le {C P : ℕ} {I D : Finset ℕ}
    (hI : I ⊆ Icc 1 C) (hB : BThreshold C < P ^ 2)
    (hD : ∀ p ∈ D, p.Prime ∧ P ≤ p ∧
      ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ (∑ a ∈ A, (1 : ℚ) / a) = 1 ∧
        (cofactorSet A p).Nonempty ∧ cofactorSet A p ⊆ I) :
    D.card ≤ 2 ^ I.card - 1 := by
  refine (card_le_card ?_).trans (candidatePrimes_card_le hI hB)
  intro p hp
  obtain ⟨prime, hlo, A, pos, hsum, hne, sub⟩ := hD p hp
  exact (mem_candidatePrimes_iff hI).mpr ⟨prime, hlo, cofactorSet A p, hne, sub,
    prime_dvd_cofactorNumerator pos hsum prime (sub.trans hI)⟩

/-- A common interval [L,C] of cofactors suffices for the bound even
when different exceptional sets witness different primes. -/
theorem exceptional_activated_primes_card_le {L C P : ℕ} {D : Finset ℕ}
    (hL : 1 ≤ L) (hB : BThreshold C < P ^ 2)
    (hD : ∀ p ∈ D, p.Prime ∧ P ≤ p ∧
      ∃ A : Finset ℕ, ∃ hA : IsExceptionalSet A,
        (L - 1) * p < A.min' hA.nonempty ∧ A.max' hA.nonempty < (C + 1) * p ∧
        ∃ a ∈ A, p ∣ a) :
    D.card ≤ 2 ^ (C + 1 - L) - 1 := by
  rw [← Nat.card_Icc]
  refine activated_primes_card_le (I := Icc L C)
    (fun _ hj => mem_Icc.mpr ⟨hL.trans (mem_Icc.mp hj).1, (mem_Icc.mp hj).2⟩) hB ?_
  intro p hp
  obtain ⟨prime, hlo, A, hA, hmin, hmax, a, ha, hd⟩ := hD p hp
  refine ⟨prime, hlo, A, fun b hb => lt_of_lt_of_le (by decide) (hA.two_le b hb),
    hA.sum_inv_eq_one, ⟨a / p, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hd⟩, rfl⟩⟩, ?_⟩
  intro j hj
  have mem := (mem_cofactorSet prime.pos).mp hj
  have lo := Nat.lt_of_mul_lt_mul_right (hmin.trans_le (A.min'_le _ mem))
  have hi := Nat.lt_of_mul_lt_mul_right ((A.le_max' _ mem).trans_lt hmax)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- The cofactor interval of a prime forced by a shift of a top-half prime.
The harmonic inequality gives (L-1) * r < min A without rounding e^2. -/
theorem candidate_of_shifted_prime {M C L P q r : ℕ}
    (hex : ExceptionalMax M) (hM : 200 ≤ M)
    (hq : q.Prime) (hhalf : M < 2*q) (hhigh : q < M)
    (hr : r.Prime) (hP : P ≤ r) (hd : r ∣ q-1 ∨ r ∣ q+1)
    (hC : C*r ≤ M) (hC' : M < (C+1)*r)
    (hL : 1 ≤ L) (hlow : Real.exp 2 * ((L-1 : ℕ) : ℝ) ≤ C) :
    r ∈ candidatePrimes C P (Icc L C) := by
  obtain ⟨A,hA,rfl⟩ := hex
  have hsmall := Scheme2.five_mul_min_le_two_mul_max hA hM
  have hm : (L-1)*r < A.min' hA.nonempty := by
    have h1 := (Scheme3.min_transcendental_sandwich hA).1
    have hh : Real.exp 2 * (↑((L-1)*r : ℕ) : ℝ) < Real.exp 2 * (A.min' hA.nonempty : ℝ) := by
      rw [Nat.cast_mul, ← mul_assoc]
      have hc : (C : ℝ) * r ≤ A.max' hA.nonempty := by exact_mod_cast hC
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg r)).trans hc)
        (lt_trans (lt_add_one _) h1)
    exact_mod_cast (lt_of_mul_lt_mul_left hh (Real.exp_pos _).le)
  have hone : BThreshold 1 = 1 := by decide
  have hn := neighbors_of_excluded_multiple (j := 1) (C := 1) hA hq hhalf
    (by rw [hone]; exact hq.one_lt) (by omega) (by omega)
  simp only [one_mul] at hn
  have hw : ∃ a ∈ A, r ∣ a := hd.elim (fun h => ⟨_,hn.1,h⟩) (fun h => ⟨_,hn.2,h⟩)
  obtain ⟨a,ha,hdiv⟩ := hw
  have hI : Icc L C ⊆ Icc 1 C :=
    fun i hi => mem_Icc.mpr ⟨hL.trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  have hS : cofactorSet A r ⊆ Icc L C := by
    intro j hj
    have hj' := (mem_cofactorSet hr.pos).mp hj
    have lo := Nat.lt_of_mul_lt_mul_right (hm.trans_le (A.min'_le _ hj'))
    have hi := Nat.lt_of_mul_lt_mul_right ((A.le_max' _ hj').trans_lt hC')
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact (mem_candidatePrimes_iff hI).mpr ⟨hr, hP, cofactorSet A r,
    ⟨a/r, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hdiv⟩, rfl⟩⟩, hS,
    prime_dvd_cofactorNumerator (fun b hb => lt_of_lt_of_le (by decide) (hA.two_le b hb))
      hA.sum_inv_eq_one hr (hS.trans hI)⟩

/-- Count distinct divisors of shifts, rather than shifts with multiplicity. -/
theorem not_exceptionalMax_of_shifted_prime_count {M C L P : ℕ} {D : Finset ℕ}
    (hM : 200 ≤ M) (hL : 1 ≤ L) (hlow : Real.exp 2 * ((L-1 : ℕ) : ℝ) ≤ C)
    (hB : BThreshold C < P^2)
    (hD : ∀ r ∈ D, r.Prime ∧ P ≤ r ∧ C*r ≤ M ∧ M < (C+1)*r ∧
      ∃ q : ℕ, q.Prime ∧ M < 2*q ∧ q < M ∧ (r ∣ q-1 ∨ r ∣ q+1))
    (hcount : 2^(C+1-L) ≤ D.card) : ¬ ExceptionalMax M := by
  intro hex
  have hI : Icc L C ⊆ Icc 1 C :=
    fun i hi => mem_Icc.mpr ⟨hL.trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  have hsub : D ⊆ candidatePrimes C P (Icc L C) := by
    intro r hr
    obtain ⟨hp,hP,hC,hC',q,hq,hhalf,hhi,hd⟩ := hD r hr
    exact candidate_of_shifted_prime hex hM hq hhalf hhi hp hP hd hC hC' hL hlow
  have bound := (card_le_card hsub).trans (candidatePrimes_card_le hI hB)
  rw [Nat.card_Icc] at bound
  have pos : 0 < 2^(C+1-L) := by positivity
  omega

end Erdos287.Scheme4
