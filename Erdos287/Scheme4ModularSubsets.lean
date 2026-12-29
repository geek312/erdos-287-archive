import Erdos287.SharedBasic

/-!
# Modular restrictions on cofactors and on forced neighbours

At a prime p, clearing one factor of p leaves a congruence for a subset
of the short cofactor interval. The integral congruence holds without an
upper bound on the denominators. Only the reciprocal version in ZMod p
needs the cofactors to be units. No gap condition enters until the last
section.
-/

namespace Erdos287.Scheme4

open Finset

/-- The distinct cofactors of denominators divisible by p. -/
def cofactorSet (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (A.filter (p ∣ ·)).image (· / p)

private theorem div_injOn_multiples (A : Finset ℕ) (p : ℕ) :
    Set.InjOn (fun n => n / p) (↑(A.filter (p ∣ ·)) : Set ℕ) := by
  intro a ha b hb h
  simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2, Nat.div_mul_cancel (mem_filter.mp hb).2]
    using congrArg (· * p) h

theorem card_cofactorSet (A : Finset ℕ) (p : ℕ) :
    (cofactorSet A p).card = (A.filter (p ∣ ·)).card :=
  card_image_of_injOn (div_injOn_multiples A p)

theorem mem_cofactorSet {A : Finset ℕ} {p j : ℕ} (hp : 0 < p) :
    j ∈ cofactorSet A p ↔ j * p ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hd⟩ := mem_filter.mp ha
    rwa [Nat.div_mul_cancel hd]
  · intro h
    exact mem_image.mpr ⟨j*p, mem_filter.mpr ⟨h, dvd_mul_left p j⟩, Nat.mul_div_cancel j hp⟩

theorem cofactorSet_subset {A : Finset ℕ} {M p : ℕ}
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hp : 0 < p) :
    cofactorSet A p ⊆ Icc 1 (M / p) := by
  intro j hj
  obtain ⟨hpos, hle⟩ := hA _ ((mem_cofactorSet hp).mp hj)
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hpos),
    (Nat.le_div_iff_mul_le hp).mpr hle⟩

/-- The elementary symmetric numerator vanishes modulo p. The statement
also holds when p² divides a denominator. -/
theorem prime_dvd_harmonic_numerator_of_sum_eq_one
    {A : Finset ℕ} (pos : ∀ a ∈ A, 0 < a)
    (hsum : (∑ a ∈ A, (1 : ℚ) / a) = 1) {p : ℕ} (hp : p.Prime) :
    p ∣ ∑ j ∈ cofactorSet A p, ∏ i ∈ (cofactorSet A p).erase j, i := by
  let S := cofactorSet A p
  let L := ∏ i ∈ S, i
  have hL (a : ℕ) (ha : a ∈ A) (hd : p ∣ a) : a / p ∣ L :=
    dvd_prod_of_mem (fun i => i) (show a / p ∈ S from
      mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hd⟩, rfl⟩)
  have hdiv : p ∣ ∑ a ∈ A.filter (p ∣ ·), L / (a / p) := by
    simpa only [pow_one] using Erdos287GapTheory.topLayer (S := A) (e := 1) (L := L)
      hp Nat.zero_lt_one (fun a ha => (pos _ ha).ne')
      (by simpa only [one_div] using hsum) (by simpa only [pow_one] using hL)
  rw [← sum_image (f := fun j => L / j) (div_injOn_multiples A p)] at hdiv
  have heq : (∑ j ∈ S, L / j) = ∑ j ∈ S, ∏ i ∈ S.erase j, i := by
    apply sum_congr rfl
    intro j hj
    have hpos := pos _ ((mem_cofactorSet hp.pos).mp hj)
    have hjpos : 0 < j := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
    change (∏ i ∈ S, i) / j = _
    rw [← prod_erase_mul S (fun i => i) hj, Nat.mul_div_cancel _ hjpos]
  exact heq ▸ (show p ∣ ∑ j ∈ S, L / j from hdiv)

theorem prime_dvd_harmonic_numerator {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p : ℕ} (hp : p.Prime) :
    p ∣ ∑ j ∈ cofactorSet A p, ∏ i ∈ (cofactorSet A p).erase j, i :=
  prime_dvd_harmonic_numerator_of_sum_eq_one
    (fun a ha => lt_of_lt_of_le (by decide) (hA.two_le a ha)) hA.sum_inv_eq_one hp

/-- In the range M < p² every cofactor is a unit and the modular
reciprocal sum itself vanishes. -/
theorem cofactor_sum_inv_eq_zero
    {A : Finset ℕ} {M : ℕ} (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (hsum : (∑ a ∈ A, (1 : ℚ) / a) = 1)
    {p : ℕ} (hp : p.Prime) (hM : M / p < p) :
    (∑ j ∈ cofactorSet A p, (j : ZMod p)⁻¹) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let S := cofactorSet A p
  have units (j : ℕ) (hj : j ∈ S) : (j : ZMod p) ≠ 0 := by
    obtain ⟨hpos, hle⟩ := mem_Icc.mp (cofactorSet_subset hA hp.pos hj)
    intro hz
    exact (hle.trans_lt hM).not_ge (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have nz : (∏ i ∈ S, (i : ZMod p)) ≠ 0 := prod_ne_zero_iff.mpr units
  have hd := prime_dvd_harmonic_numerator_of_sum_eq_one (fun a ha => (hA a ha).1) hsum hp
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  apply mul_left_cancel₀ nz
  rw [mul_zero, mul_sum]
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro j hj
  rw [← prod_erase_mul S (fun i => (i : ZMod p)) hj, mul_assoc, mul_inv_cancel₀ (units _ hj),
    mul_one]

/-! ## A polynomial exclusion threshold -/

/-- A nonempty cofactor set of size at most r would produce a strictly
positive numerator bounded by r C^(r-1). Neither C < p nor a gap
restriction is required for this argument. -/
theorem cofactorSet_empty_or_card_gt_of_sum_eq_one
    {A : Finset ℕ} (pos : ∀ a ∈ A, 0 < a)
    (hsum : (∑ a ∈ A, (1 : ℚ) / a) = 1)
    {p C r : ℕ} (hp : p.Prime) (hbound : ∀ a ∈ A, a / p ≤ C)
    (hsmall : r * C ^ (r - 1) < p) :
    cofactorSet A p = ∅ ∨ r + 1 ≤ (cofactorSet A p).card := by
  let S := cofactorSet A p
  by_cases hS : S = ∅
  · exact Or.inl hS
  right
  change r + 1 ≤ S.card
  by_contra! hcard
  have hle : S.card ≤ r := by omega
  have bounds (j : ℕ) (hj : j ∈ S) : 0 < j ∧ j ≤ C := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    obtain ⟨ha, hd⟩ := mem_filter.mp ha
    refine ⟨Nat.pos_of_ne_zero (fun hz => (pos _ ha).ne' ?_), hbound a ha⟩
    simpa only [hz, zero_mul] using (Nat.div_mul_cancel hd).symm
  have ne := nonempty_iff_ne_empty.mpr hS
  have Cpos : 0 < C := by
    obtain ⟨j, hj⟩ := ne
    exact (bounds j hj).1.trans_le (bounds j hj).2
  have numpos : 0 < ∑ j ∈ S, ∏ i ∈ S.erase j, i :=
    sum_pos (fun _ _ => prod_pos (fun i hi => (bounds i (mem_of_mem_erase hi)).1)) ne
  have large : p ≤ ∑ j ∈ S, ∏ i ∈ S.erase j, i :=
    Nat.le_of_dvd numpos (prime_dvd_harmonic_numerator_of_sum_eq_one pos hsum hp)
  apply large.not_gt
  calc
    _ ≤ ∑ _j ∈ S, C ^ (r - 1) := by
      refine sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∏ _i ∈ S.erase j, C :=
          prod_le_prod' (fun i hi => (bounds i (mem_of_mem_erase hi)).2)
        _ = C ^ (S.card - 1) := by rw [prod_const, card_erase_of_mem hj]
        _ ≤ C ^ (r - 1) := Nat.pow_le_pow_right Cpos (Nat.sub_le_sub_right hle 1)
    _ = S.card * C ^ (r - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ r * C ^ (r - 1) := Nat.mul_le_mul_right _ hle
    _ < p := hsmall

theorem cofactorSet_empty_or_card_gt {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p C r : ℕ} (hp : p.Prime) (hM : A.max' hA.nonempty < (C + 1) * p)
    (hsmall : r * C ^ (r - 1) < p) :
    cofactorSet A p = ∅ ∨ r + 1 ≤ (cofactorSet A p).card := by
  refine cofactorSet_empty_or_card_gt_of_sum_eq_one
    (fun a ha => lt_of_lt_of_le (by decide) (hA.two_le a ha)) hA.sum_inv_eq_one hp ?_ hsmall
  exact fun a ha => Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul hp.pos).mpr ((A.le_max' a ha).trans_lt hM))

/-- A uniform multiplicity estimate in terms of the maximum M alone. -/
theorem multiples_of_prime_gt_of_sum_eq_one {A : Finset ℕ} {M : ℕ}
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hsum : (∑ a ∈ A, (1 : ℚ) / a) = 1)
    {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hM : r * M ^ (r - 1) < p ^ r) :
    (∀ a ∈ A, ¬p ∣ a) ∨ r + 1 ≤ (A.filter (p ∣ ·)).card := by
  have hsmall : r * (M / p) ^ (r - 1) < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ (r - 1))
    calc
      _ = r * (M / p * p) ^ (r - 1) := by rw [mul_pow, mul_assoc]
      _ ≤ r * M ^ (r - 1) := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)
      _ < p ^ r := hM
      _ = p * p ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
  have hbound (a : ℕ) (ha : a ∈ A) : a / p ≤ M / p := Nat.div_le_div_right (hA a ha).2
  rcases cofactorSet_empty_or_card_gt_of_sum_eq_one (fun a ha => (hA a ha).1)
      hsum hp hbound hsmall with hempty | hcard
  · left
    intro a ha hd
    have mem : a / p ∈ cofactorSet A p :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hd⟩, rfl⟩
    simp only [hempty, notMem_empty] at mem
  · exact Or.inr (by rwa [card_cofactorSet] at hcard)

private theorem bounds_of_exceptional {A : Finset ℕ} (hA : IsExceptionalSet A) :
    ∀ a ∈ A, 0 < a ∧ a ≤ A.max' hA.nonempty :=
  fun a ha => ⟨lt_of_lt_of_le (by decide) (hA.two_le a ha), A.le_max' a ha⟩

theorem three_multiples_of_prime_gt_sqrt {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p : ℕ} (hp : p.Prime) (hM : 2 * A.max' hA.nonempty < p ^ 2) :
    (∀ a ∈ A, ¬p ∣ a) ∨ 3 ≤ (A.filter (p ∣ ·)).card :=
  multiples_of_prime_gt_of_sum_eq_one (bounds_of_exceptional hA) hA.sum_inv_eq_one
    hp (r := 2) (by decide) (by simpa only [show 2 - 1 = (1 : ℕ) by decide, pow_one] using hM)

theorem four_multiples_of_prime_gt_cbrt {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p : ℕ} (hp : p.Prime) (hM : 3 * (A.max' hA.nonempty) ^ 2 < p ^ 3) :
    (∀ a ∈ A, ¬p ∣ a) ∨ 4 ≤ (A.filter (p ∣ ·)).card :=
  multiples_of_prime_gt_of_sum_eq_one (bounds_of_exceptional hA) hA.sum_inv_eq_one
    hp (r := 3) (by decide) hM

/-! ## Activation by the two neighbours of an excluded multiple -/

theorem neighbors_of_excluded_multiple {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j C : ℕ} (hq : q.Prime) (hM : A.max' hA.nonempty < (C + 1) * q)
    (hB : BThreshold C < q)
    (hmin : A.min' hA.nonempty < j * q) (hmax : j * q < A.max' hA.nonempty) :
    j * q - 1 ∈ A ∧ j * q + 1 ∈ A := by
  have hC : 1 ≤ C := by
    have lower := Nat.le_of_dvd (show 0 < j*q by omega) (dvd_mul_left q j)
    by_contra! bad
    have : C = 0 := by omega
    rw [this, zero_add, one_mul] at hM
    omega
  have absent : j * q ∉ A := fun h =>
    prime_multiple_excluded hA hq hC hM hB _ h (dvd_mul_left q j)
  refine ⟨?_, (hA.gap_le_two _ hmin.le hmax).resolve_left absent⟩
  apply (hA.gap_le_two _ (by omega) (by omega)).resolve_right
  rwa [Nat.sub_add_cancel (by omega)]

/-- Every large prime divisor of either forced neighbour activates its
entire cofactor set. The vanishing sum uses all selected cofactors, not
necessarily a four-element subcollection. -/
theorem cascade_four_multiples_of_shifted_large_prime
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j C : ℕ} (hq : q.Prime) (hM : A.max' hA.nonempty < (C + 1) * q)
    (hB : BThreshold C < q)
    (hmin : A.min' hA.nonempty < j * q) (hmax : j * q < A.max' hA.nonempty) :
    (j * q - 1 ∈ A ∧ j * q + 1 ∈ A) ∧
    ∀ r : ℕ, r.Prime → (r ∣ j * q - 1 ∨ r ∣ j * q + 1) →
      3 * (A.max' hA.nonempty) ^ 2 < r ^ 3 →
      4 ≤ (A.filter (r ∣ ·)).card ∧ 4 ≤ (cofactorSet A r).card ∧
      cofactorSet A r ⊆ Icc 1 (A.max' hA.nonempty / r) ∧
      (∀ i ∈ cofactorSet A r, i * r ∈ A) ∧
      (r ∣ ∑ i ∈ cofactorSet A r, ∏ k ∈ (cofactorSet A r).erase i, k) ∧
      (∑ i ∈ cofactorSet A r, (i : ZMod r)⁻¹) = 0 := by
  have neighbors := neighbors_of_excluded_multiple hA hq hM hB hmin hmax
  refine ⟨neighbors, ?_⟩
  intro r hr hd hbig
  have count : 4 ≤ (A.filter (r ∣ ·)).card := by
    apply (four_multiples_of_prime_gt_cbrt hA hr hbig).resolve_left
    intro absent
    exact hd.elim (absent _ neighbors.1) (absent _ neighbors.2)
  have hu : A.max' hA.nonempty / r < r := by
    apply (Nat.div_lt_iff_lt_mul hr.pos).mpr
    by_contra! small
    have : r ^ 3 ≤ (A.max' hA.nonempty) ^ 2 := calc
      r ^ 3 ≤ r ^ 4 := Nat.pow_le_pow_right hr.pos (by decide)
      _ = (r * r) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left small 2
    omega
  exact ⟨count, by rwa [card_cofactorSet], cofactorSet_subset (bounds_of_exceptional hA) hr.pos,
    fun _ hi => (mem_cofactorSet hr.pos).mp hi, prime_dvd_harmonic_numerator hA hr,
    cofactor_sum_inv_eq_zero (bounds_of_exceptional hA) hA.sum_inv_eq_one hr hu⟩

/-! ## Packing the possible modular subsets -/

/-- Index zero leaves the set fixed. A positive index changes one bit. -/
private def changeBit (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  if j = 0 then S else if j ∈ S then S.erase j else insert j S

private theorem changeBit_twice (S : Finset ℕ) (j : ℕ) :
    changeBit (changeBit S j) j = S := by
  by_cases h : j = 0
  · simp [changeBit, h]
  by_cases hj : j ∈ S
  · simp [changeBit, h, hj]
  · simp [changeBit, h, hj, erase_insert hj]

private theorem changeBit_signature {p : ℕ} (hp : p.Prime)
    {S : Finset ℕ} {w : ZMod p} (hsum : (∑ i ∈ S, (i : ZMod p)⁻¹) = w) (j : ℕ) :
    ((∑ i ∈ changeBit S j, (i : ZMod p)⁻¹) - w)⁻¹ = (j : ZMod p) ∨
    ((∑ i ∈ changeBit S j, (i : ZMod p)⁻¹) - w)⁻¹ = -(j : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : j = 0
  · simp [changeBit, h, hsum]
  by_cases hj : j ∈ S
  · right
    simp only [changeBit, if_neg h, if_pos hj, sum_erase_eq_sub hj, hsum]
    rw [sub_sub_cancel_left, inv_neg, inv_inv]
  · left
    simp [changeBit, h, hj, sum_insert hj, hsum]

private theorem marker_unique {C p i j : ℕ} (hp : p.Prime) (hC : 2 * C < p)
    (hi : i ≤ C) (hj : j ≤ C) {z : ZMod p}
    (hzi : z = i ∨ z = -(i : ZMod p)) (hzj : z = j ∨ z = -(j : ZMod p)) :
    i = j := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have same (h : (i : ZMod p) = j) : i = j := by
    have eq := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (show i < p by omega),
      ZMod.val_natCast_of_lt (show j < p by omega)] at eq
  have opposite (h : (i : ZMod p) + j = 0) : i = j := by
    rw [← Nat.cast_add] at h
    have eq := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (show i + j < p by omega), ZMod.val_zero] at eq
    omega
  rcases hzi with h | h <;> rcases hzj with g | g
  · exact same (h.symm.trans g)
  · exact opposite (eq_neg_iff_add_eq_zero.mp (h.symm.trans g))
  · exact opposite (neg_eq_iff_add_eq_zero.mp (h.symm.trans g))
  · exact same (neg_injective (h.symm.trans g))

/-- Distinct subsets with the same modular reciprocal sum have disjoint
radius-one Hamming balls when p > 2C. The ambient set I and target w
are arbitrary so that fixed cofactors can be removed in advance. -/
theorem harmonic_family_packing {C p : ℕ} (hp : p.Prime) (hC : 2 * C < p)
    {I : Finset ℕ} (hI : I ⊆ Icc 1 C)
    {F : Finset (Finset ℕ)} {w : ZMod p}
    (hF : ∀ S ∈ F, S ⊆ I ∧ (∑ j ∈ S, (j : ZMod p)⁻¹) = w) :
    F.card * (I.card + 1) ≤ 2 ^ I.card := by
  have hz : 0 ∉ I := fun h => by have := (mem_Icc.mp (hI h)).1; omega
  have markerBound {i : ℕ} (hi : i ∈ insert 0 I) : i ≤ C := by
    rcases mem_insert.mp hi with rfl | h
    · exact Nat.zero_le _
    · exact (mem_Icc.mp (hI h)).2
  rw [← card_insert_of_notMem hz, ← card_product, ← card_powerset]
  apply card_le_card_of_injOn (fun x => changeBit x.1 x.2)
  · rintro ⟨S, i⟩ hx
    obtain ⟨hS, hi⟩ := mem_product.mp hx
    have sub := (hF S hS).1
    change changeBit S i ∈ I.powerset
    apply mem_powerset.mpr
    by_cases h : i = 0
    · simpa only [changeBit, if_pos h] using sub
    have hiI : i ∈ I := (mem_insert.mp hi).resolve_left h
    unfold changeBit
    rw [if_neg h]
    split
    · exact (erase_subset _ _).trans sub
    · exact insert_subset hiI sub
  · rintro ⟨S, i⟩ hx ⟨T, j⟩ hy heq
    obtain ⟨hS, hi⟩ := mem_product.mp hx
    obtain ⟨hT, hj⟩ := mem_product.mp hy
    change changeBit S i = changeBit T j at heq
    have sig := changeBit_signature hp (hF S hS).2 i
    rw [heq] at sig
    have ij := marker_unique hp hC (markerBound hi) (markerBound hj) sig
      (changeBit_signature hp (hF T hT).2 j)
    change i = j at ij
    subst j
    have eq := congrArg (fun U => changeBit U i) heq
    simp only [changeBit_twice] at eq
    exact Prod.ext eq rfl

/-- A direct count of all zero-sum subsets of the full cofactor interval. -/
theorem zero_sum_cofactor_count {C p : ℕ} (hp : p.Prime) (hC : 2 * C < p) :
    ((Icc 1 C).powerset.filter (fun S : Finset ℕ => (∑ j ∈ S, (j : ZMod p)⁻¹) = 0)).card *
      (C + 1) ≤ 2 ^ C := by
  let F := (Icc 1 C).powerset.filter (fun S : Finset ℕ => (∑ j ∈ S, (j : ZMod p)⁻¹) = 0)
  have bound := harmonic_family_packing hp hC (I := Icc 1 C) (F := F) (w := 0)
    (Subset.refl _) (fun S hS => ⟨mem_powerset.mp (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using bound

end Erdos287.Scheme4
