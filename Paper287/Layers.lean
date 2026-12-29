import Mathlib

/-! Finite parts of Proposition 5.5.  Large primes are specified by
the integral inequality M < p * p.  The counting estimate isolates
the prime reciprocal sum to which the paper applies Mertens' theorem. -/

namespace Paper287.Layers

open Finset

/-- The distance from x to the nearest integer. -/
noncomputable def phaseDist (x : ℝ) : ℝ := |x - round x|

/-- Every lift r of the congruence gives the same phase.
In particular this applies to the centered lift used in §5.4. -/
theorem phase_identity {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    {a r : ℤ} (hr : (m : ℤ) ∣ a + r * (p : ℤ)) :
    phaseDist ((((a : ZMod p) * (m : ZMod p)⁻¹).val : ℝ) / p) =
      phaseDist ((r : ℝ) / m + (a : ℝ) / (m * (p : ℝ))) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := hr
  let z : ZMod p := a * (m : ZMod p)⁻¹
  have hm' : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hpm
  have hz : ((z.val : ℤ) : ZMod p) = (b : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have ht := congrArg (fun t : ℤ => (t : ZMod p)) hb
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero] at ht
    dsimp [z]
    rw [ht, mul_comm (m : ZMod p), mul_assoc, mul_inv_cancel₀ hm', mul_one]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hz)
  have hbk : b = k * (p : ℤ) + z.val := by
    rw [mul_comm k]
    exact sub_eq_iff_eq_add.mp hk
  have hbr : (a : ℝ) + r * (p : ℝ) = m * ((k : ℝ) * p + z.val) := by
    rw [hbk] at hb
    exact_mod_cast hb
  have hp0 := hp.pos
  have he : (r : ℝ) / m + (a : ℝ) / (m * (p : ℝ)) =
      (k : ℝ) + (z.val : ℝ) / p := by
    field_simp
    linarith
  rw [he]
  change phaseDist ((z.val : ℝ) / p) = _
  simp only [phaseDist, round_intCast_add, Int.cast_add]
  congr 1
  ring

/-- The p-layer of the actual denominators. -/
def sites (A : Finset ℕ) (p : ℕ) := A.filter (p ∣ ·)

/-- The set A_p of cofactors. -/
def cofactors (A : Finset ℕ) (p : ℕ) := (sites A p).image (· / p)

/-- The empty layer has common denominator one. -/
def commonDen (A : Finset ℕ) (p : ℕ) := (cofactors A p).lcm id

def mass (A : Finset ℕ) : ℚ := ∑ n ∈ A, (1 : ℚ) / n

variable {A : Finset ℕ} {L M p q m : ℕ}

theorem mem_cofactors (hp : 0 < p) : m ∈ cofactors A p ↔ p * m ∈ A := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hd⟩ := mem_filter.mp hn
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨p*m, mem_filter.mpr ⟨h, dvd_mul_right p m⟩,
      Nat.mul_div_cancel_left m hp⟩

theorem mass_cofactors (A : Finset ℕ) (hp : 0 < p) :
    mass (cofactors A p) = p * mass (sites A p) := by
  unfold mass
  rw [Finset.mul_sum]
  refine sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨(mem_cofactors hp).mp hm, dvd_mul_right p m⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hp h
  · intro n hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    exact ⟨n / p, (mem_cofactors hp).mpr (by rwa [Nat.mul_div_cancel' hd]),
      Nat.mul_div_cancel' hd⟩
  · intro m _
    rw [Nat.cast_mul, one_div, one_div, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (p : ℚ) ≠ 0), one_mul]

private theorem product_gt (hp : M < p * p) (hq : M < q * q) :
    M < p * q := by
  rcases le_total p q with h | h
  · exact lt_of_lt_of_le hp (Nat.mul_le_mul_left p h)
  · exact lt_of_lt_of_le hq (Nat.mul_le_mul_right q h)

/-- Each prime above the square-root threshold misses the lcm of every
large-prime cofactor layer, including its own. -/
theorem coprime_commonDen (hA : A ⊆ Ioc 0 M) (hp : M < p * p)
    (hq : q.Prime) (hqM : M < q * q) : q.Coprime (commonDen A p) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  apply Nat.Coprime.of_dvd_right (Finset.lcm_dvd_prod (cofactors A p) id)
  refine Nat.coprime_prod_right_iff.mpr fun m hm => hq.coprime_iff_not_dvd.mpr ?_
  obtain ⟨hpos, hle⟩ := mem_Ioc.mp (hA ((mem_cofactors hp0).mp hm))
  intro hd
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  exact (product_gt hp hqM).not_ge ((Nat.mul_le_mul_left p (Nat.le_of_dvd hm0 hd)).trans hle)

private theorem den_layer_dvd (hA : A ⊆ Ioc 0 M) (hp : 0 < p) :
    (mass (sites A p)).den ∣ p * commonDen A p := by
  apply (Finset.Rat.den_sum_dvd_lcm_den (sites A p) (fun n => (1 : ℚ) / n)).trans
  refine lcm_dvd fun n hn => ?_
  obtain ⟨hn', hd⟩ := mem_filter.mp hn
  rw [one_div, Rat.inv_natCast_den_of_pos (mem_Ioc.mp (hA hn')).1]
  have hd' : n / p ∣ commonDen A p :=
    Finset.dvd_lcm (f := id) ((mem_cofactors hp).mpr (by rwa [Nat.mul_div_cancel' hd]))
  simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_left p hd'

private theorem fraction_den_dvd (c Q : ℕ) : ((c : ℚ) / Q).den ∣ Q := by
  have h := Rat.den_dvd (c : ℤ) (Q : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
  exact_mod_cast h

private theorem fraction_of_den_dvd {x : ℚ} {Q : ℕ} (hx : 0 ≤ x) (hQ : Q ≠ 0)
    (h : x.den ∣ Q) : ∃ c : ℕ, x = (c : ℚ) / Q := by
  obtain ⟨t, ht⟩ := h
  have ht0 : t ≠ 0 := by rintro rfl; simp [ht] at hQ
  have hnum : (x.num.toNat : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  refine ⟨x.num.toNat * t, ?_⟩
  rw [ht, Nat.cast_mul, Nat.cast_mul, hnum, mul_div_mul_right _ _ (by positivity : (t : ℚ) ≠ 0),
    Rat.num_div_den]

/-- Proposition 5.5, denominator criterion with a nonnegative integral witness. -/
theorem denominator_criterion (hA : A ⊆ Ioc 0 M) (hp : p.Prime) (hpM : M < p * p) :
    p.Coprime (mass (sites A p)).den ↔
      ∃ c : ℕ, mass (cofactors A p) = (c : ℚ) * p / commonDen A p := by
  have hcop := coprime_commonDen hA hpM hp hpM
  rw [mass_cofactors _ hp.pos]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro h
    have hQ : commonDen A p ≠ 0 := by
      intro hz
      exact hp.coprime_iff_not_dvd.mp hcop (hz ▸ dvd_zero p)
    obtain ⟨c, hc⟩ := fraction_of_den_dvd
      (by unfold mass; positivity) hQ
      (h.symm.dvd_of_dvd_mul_left (den_layer_dvd hA hp.pos))
    refine ⟨c, ?_⟩
    rw [hc]
    ring
  · rintro ⟨c, hc⟩
    rw [mul_comm (c : ℚ), mul_div_assoc] at hc
    rw [mul_left_cancel₀ hp0 hc]
    exact Nat.Coprime.of_dvd_right (fraction_den_dvd _ _) hcop

/-- Once p is absent from the reduced denominator, every other prime
above the same threshold is absent as well. -/
theorem denominator_cutoff (hA : A ⊆ Ioc 0 M) (hp : p.Prime) (hpM : M < p * p)
    (hc : p.Coprime (mass (sites A p)).den) (hq : q.Prime) (hqM : M < q * q) :
    ¬ q ∣ (mass (sites A p)).den :=
  hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right
    (hc.symm.dvd_of_dvd_mul_left (den_layer_dvd hA hp.pos)) (coprime_commonDen hA hpM hq hqM))

/-- Two distinct primes greater than √M cannot divide the same
positive denominator up to M. -/
theorem disjoint_sites (hA : A ⊆ Ioc 0 M) (hp : p.Prime) (hpM : M < p * p)
    (hq : q.Prime) (hqM : M < q * q) (hne : p ≠ q) :
    Disjoint (sites A p) (sites A q) := by
  refine Finset.disjoint_left.mpr fun n hn hn' => ?_
  obtain ⟨ha,hdp⟩ := mem_filter.mp hn
  have hdq := (mem_filter.mp hn').2
  obtain ⟨hpos,hle⟩ := mem_Ioc.mp (hA ha)
  have hd := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hdp hdq
  exact (product_gt hpM hqM).not_ge ((Nat.le_of_dvd hpos hd).trans hle)

/-- Exact count with both endpoints rounded down. -/
theorem card_sites (L M : ℕ) (hp : 0 < p) :
    (sites (Ioc L M) p).card = M / p - L / p := by
  rw [← Nat.card_Ioc]
  symm
  have mem (m : ℕ) : m ∈ Ioc (L / p) (M / p) ↔ p * m ∈ Ioc L M := by
    rw [mem_Ioc, mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, mul_comm m]
  refine card_bij (fun m _ => p * m) ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨(mem m).mp hm, dvd_mul_right p m⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hp h
  · intro n hn
    obtain ⟨ha,hd⟩ := mem_filter.mp hn
    exact ⟨n/p, (mem _).mpr (by rwa [Nat.mul_div_cancel' hd]), Nat.mul_div_cancel' hd⟩

private theorem quotient_bounds (n : ℕ) (hp : 0 < p) :
    ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p ∧ (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
  have h : 0 < (p : ℝ) := by positivity
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n p
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hp

private theorem site_error (hLM : L ≤ M) (hp : 0 < p) :
    |((sites (Ioc L M) p).card : ℝ) - ((M : ℝ) - L) * (1 / p)| ≤ 1 := by
  rw [card_sites _ _ hp, Nat.cast_sub (Nat.div_le_div_right hLM), mul_one_div, sub_div, abs_le]
  obtain ⟨h₁,h₂⟩ := quotient_bounds M hp
  obtain ⟨h₃,h₄⟩ := quotient_bounds L hp
  constructor <;> linarith

/-- The finite coverage estimate, with error at most one per prime.
The upper cutoff may be chosen arbitrarily inside the prime set P. -/
theorem coverage_error (hLM : L ≤ M) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ M < p * p) :
    |((P.biUnion (sites (Ioc L M))).card : ℝ) -
      ((M : ℝ) - L) * ∑ p ∈ P, (1 : ℝ) / p| ≤ (P.card : ℝ) := by
  have hI : Ioc L M ⊆ Ioc 0 M := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.zero_le L |>.trans_lt h1, h2⟩
  have hd : (P : Set ℕ).PairwiseDisjoint (sites (Ioc L M)) :=
    fun p hp q hq hne => disjoint_sites hI (hP p hp).1 (hP p hp).2
      (hP q hq).1 (hP q hq).2 hne
  rw [Finset.card_biUnion hd, Nat.cast_sum, Finset.mul_sum, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ P, (1 : ℝ) := sum_le_sum fun p hp => site_error hLM (hP p hp).1.pos
    _ = _ := by simp

end Paper287.Layers
