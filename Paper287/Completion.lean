import Paper287.Layers

/-! The finite high-frequency argument of Lemma 3.3.  For each base m
we first choose a prime power missed by m times the nearest integer.
This avoids a union bound over the primes. -/

namespace Paper287.Completion

open Finset Paper287.Layers
noncomputable section

def nearest (h : ℤ) (m : ℕ) : ℕ := (round ((h : ℝ) / m)).natAbs

def energy (S : Finset ℕ) (h : ℤ) : ℝ :=
  ∑ n ∈ S, phaseDist ((h : ℝ) / n) ^ 2

variable {h : ℤ} {m n Q K t : ℕ} {D b : ℝ} {S B T : Finset ℕ}

/-- The rounded multiple is strictly inside the forbidden interval,
for either sign of the frequency. -/
theorem nearest_between (hm : 0 < m) (hsmall : m < 2 * h.natAbs)
    (hh : 2 * h.natAbs ≤ Q) : 0 < m * nearest h m ∧ m * nearest h m < Q := by
  let z := round ((h : ℝ) / m)
  have hm' : 0 < (m : ℝ) := by positivity
  have h₁ : |(h : ℝ) - m * (z : ℝ)| ≤ m / 2 := by
    have g := mul_le_mul_of_nonneg_left (abs_sub_round ((h : ℝ) / m)) hm'.le
    rw [← abs_of_pos hm', ← abs_mul, abs_of_pos hm', mul_sub, mul_div_cancel₀ _ hm'.ne'] at g
    simpa only [mul_one_div] using g
  have h₂ := (abs_abs_sub_abs_le (h : ℝ) (m * (z : ℝ))).trans h₁
  rw [abs_mul, abs_of_pos hm'] at h₂
  have castAbs (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← castAbs, ← castAbs] at h₂
  have hs : (m : ℝ) < 2 * (h.natAbs : ℝ) := by exact_mod_cast hsmall
  have hq : 2 * (h.natAbs : ℝ) ≤ Q := by exact_mod_cast hh
  have h₃ : 0 < (m : ℝ) * z.natAbs ∧ (m : ℝ) * z.natAbs < Q := by
    obtain ⟨hl,hr⟩ := abs_le.mp h₂
    constructor <;> linarith
  exact_mod_cast h₃

/-- Small phase on a multiple n of m forces divisibility of one and
the same integer m · nearest(h/m), independently of n. -/
theorem divides_nearest (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n)
    (hD : 0 < D) (hle : (n : ℝ) ≤ m * D)
    (hphase : phaseDist ((h : ℝ) / n) < 1 / (4 * D)) : n ∣ m * nearest h m := by
  obtain ⟨d, rfl⟩ := hmn
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  have hd' : 0 < (d : ℝ) := by positivity
  have hm' : 0 < (m : ℝ) := by positivity
  rw [Nat.cast_mul] at hle hphase
  have hbd := le_of_mul_le_mul_left hle hm'
  let z := round ((h : ℝ) / (m * (d : ℝ)))
  have hnear : |(h : ℝ) / m - ((d : ℤ) * z : ℤ)| < 1 / 2 := by
    rw [Int.cast_mul, Int.cast_natCast,
      show (h : ℝ) / m = (d : ℝ) * (h / (m * (d : ℝ))) by field_simp,
      ← mul_sub, abs_mul, abs_of_pos hd']
    refine (mul_lt_mul_of_pos_left hphase hd').trans_le ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have he : round ((h : ℝ) / m) = (d : ℤ) * z := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hnear
    exact round_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [nearest, he, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc]
  exact dvd_mul_right _ _

/-- A maximal prime power dividing Q fails to divide the rounded
multiple. We may select the obstructing prime separately for each m. -/
theorem missing_power (hm : 0 < m) (hsmall : m < 2 * h.natAbs)
    (hh : 2 * h.natAbs ≤ Q) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ ¬ q ^ (Q.factorization q) ∣ m * nearest h m := by
  obtain ⟨hpos,hlt⟩ := nearest_between hm hsmall hh
  have hQ : Q ≠ 0 := (hpos.trans hlt).ne'
  by_contra! h
  apply hlt.not_ge
  apply Nat.le_of_dvd hpos
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk => ?_
  rcases k with _ | k
  · simp
  have hpd := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hk
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hQ).mp hk)).trans (h p hp hpd)

/-- Candidate multiples prior to discarding B or the high-energy sites. -/
def candidates (U : Finset ℕ) (D : ℝ) (Q m q : ℕ) :=
  U.filter (fun n => 0 < n ∧ m ∣ n ∧ q ^ (Q.factorization q) ∣ n ∧ (n : ℝ) ≤ m * D)

def bad (S : Finset ℕ) (h : ℤ) (D : ℝ) :=
  S.filter (fun n : ℕ => 1 / (4 * D) ≤ phaseDist ((h : ℝ) / n))

/-- Every m accounts for at least K exceptional sites among its multiples. -/
theorem many_bad_multiples (hD : 0 < D) (hm : 0 < m) (hsmall : m < 2 * h.natAbs)
    (hh : 2 * h.natAbs ≤ Q)
    (hsupply : ∀ q : ℕ, q.Prime → q ∣ Q → K ≤ (candidates (S ∪ B) D Q m q).card) :
    K ≤ ((B ∪ bad S h D).filter (m ∣ ·)).card := by
  obtain ⟨q, hq, hd, hmiss⟩ := missing_power hm hsmall hh
  refine (hsupply q hq hd).trans (card_le_card ?_)
  intro n hn
  obtain ⟨hU,hpos,hmn,hpn,hle⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_union.mpr ?_,hmn⟩
  rcases mem_union.mp hU with hs | hb
  · right
    exact mem_filter.mpr ⟨hs, le_of_not_gt fun he =>
      hmiss (hpn.trans (divides_nearest hm hpos hmn hD hle he))⟩
  · exact Or.inl hb

private theorem incidence_bound {E : Finset ℕ}
    (hlow : ∀ m ∈ T, K ≤ (E.filter (m ∣ ·)).card)
    (hhigh : ∀ n ∈ E, (T.filter (· ∣ n)).card ≤ t) :
    T.card * K ≤ E.card * t := by
  calc
    _ = ∑ _m ∈ T, K := by simp
    _ ≤ ∑ m ∈ T, (E.filter (m ∣ ·)).card := sum_le_sum hlow
    _ = ∑ n ∈ E, (T.filter (· ∣ n)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun m n : ℕ => m ∣ n)
    _ ≤ ∑ _n ∈ E, t := sum_le_sum hhigh
    _ = _ := by simp

/-- Incidence count without a factor for the number of primes. -/
theorem completion_count (hD : 0 < D) (hT : ∀ m ∈ T, 0 < m ∧ m < 2 * h.natAbs)
    (hh : 2 * h.natAbs ≤ Q)
    (hsupply : ∀ m ∈ T, ∀ q : ℕ, q.Prime → q ∣ Q →
      K ≤ (candidates (S ∪ B) D Q m q).card)
    (hdiv : ∀ n ∈ S ∪ B, n ≠ 0 ∧ n.divisors.card ≤ t) :
    T.card * K ≤ (B.card + (bad S h D).card) * t := by
  apply le_trans _ (Nat.mul_le_mul_right t (Finset.card_union_le B (bad S h D)))
  refine incidence_bound (fun m hm => many_bad_multiples hD (hT m hm).1 (hT m hm).2 hh
    (hsupply m hm)) ?_
  intro n hn
  have hU : n ∈ S ∪ B := by
    rcases mem_union.mp hn with hb | hs
    · exact mem_union_right S hb
    · exact mem_union_left B (mem_filter.mp hs).1
  refine le_trans (card_le_card ?_) (hdiv n hU).2
  intro m hm
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2, (hdiv n hU).1⟩

theorem card_bad_le (hD : 0 < D) (S : Finset ℕ) (h : ℤ) :
    ((bad S h D).card : ℝ) ≤ 16 * D ^ 2 * energy S h := by
  calc
    _ = ∑ _n ∈ bad S h D, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ bad S h D, 16 * D ^ 2 * phaseDist ((h : ℝ) / n) ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      have low := (div_le_iff₀ (by positivity : 0 < 4 * D)).mp (mem_filter.mp hn).2
      have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) low 2
      linarith
    _ ≤ ∑ n ∈ S, 16 * D ^ 2 * phaseDist ((h : ℝ) / n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [energy, Finset.mul_sum]

/-- The finite implication in Lemma 3.3. B comprises the auxiliary
deletions and endpoints. The smooth-number and shifted-exclusion estimates
in the paper are used to supply the candidates and the size inequality. -/
theorem energy_lower_bound (hD : 0 < D) (ht : 0 < t)
    (hT : ∀ m ∈ T, 0 < m ∧ m < 2 * h.natAbs) (hh : 2 * h.natAbs ≤ Q)
    (hsupply : ∀ m ∈ T, ∀ q : ℕ, q.Prime → q ∣ Q →
      K ≤ (candidates (S ∪ B) D Q m q).card)
    (hdiv : ∀ n ∈ S ∪ B, n ≠ 0 ∧ n.divisors.card ≤ t)
    (hsize : (B.card + 16 * D ^ 2 * b) * t ≤ (T.card : ℝ) * K) :
    b ≤ energy S h := by
  have hcount := completion_count hD hT hh hsupply hdiv
  have hcast : (T.card : ℝ) * K ≤ ((B.card : ℝ) + (bad S h D).card) * t := by
    exact_mod_cast hcount
  have hle := le_of_mul_le_mul_right (hsize.trans hcast) (by positivity : 0 < (t : ℝ))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * D ^ 2)
  exact (le_of_add_le_add_left hle).trans (card_bad_le hD S h)

private theorem prime_of_odd_lcm {q Y : ℕ} (hq : q.Prime)
    (hd : q ∣ ((Icc 1 Y).filter Odd).lcm id) : Odd q ∧ q ≤ Y := by
  by_contra h
  have hcop : q.Coprime (((Icc 1 Y).filter Odd).lcm id) := by
    apply Nat.Coprime.of_dvd_right (Finset.lcm_dvd_prod _ _)
    refine Nat.coprime_prod_right_iff.mpr fun n hn => hq.coprime_iff_not_dvd.mpr ?_
    obtain ⟨hi,ho⟩ := mem_filter.mp hn
    obtain ⟨hpos,hle⟩ := mem_Icc.mp hi
    intro hdiv
    exact h ⟨ho.of_dvd_nat hdiv, (Nat.le_of_dvd hpos hdiv).trans hle⟩
  exact hq.coprime_iff_not_dvd.mp hcop hd

/-- Specialization to the odd lcm through Y and the threshold in Lemma 3.3.
Only the candidate counts for odd primes at most Y are required. -/
theorem high_frequency {L Y : ℕ} {κ : ℝ}
    (hQ : Q = ((Icc 1 Y).filter Odd).lcm id) (hD : 0 < D) (ht : 0 < t)
    (hT : ∀ m ∈ T, 0 < m ∧ m ≤ L)
    (hl : L < 2 * h.natAbs) (hu : 2 * h.natAbs ≤ Q)
    (hsupply : ∀ m ∈ T, ∀ q : ℕ, q.Prime → Odd q → q ≤ Y →
      K ≤ (candidates (S ∪ B) D Q m q).card)
    (hdiv : ∀ n ∈ S ∪ B, n ≠ 0 ∧ n.divisors.card ≤ t)
    (hsize : (B.card + 16 * D ^ 2 * (Real.log Q / (4 * κ))) * t ≤ (T.card : ℝ) * K) :
    Real.log Q / (4 * κ) ≤ energy S h := by
  refine energy_lower_bound hD ht
    (fun m hm => ⟨(hT m hm).1, (hT m hm).2.trans_lt hl⟩) hu ?_ hdiv hsize
  intro m hm q hq hd
  obtain ⟨ho,hle⟩ := prime_of_odd_lcm hq (hQ ▸ hd)
  exact hsupply m hm q hq ho hle

end
end Paper287.Completion
