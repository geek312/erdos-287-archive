import Erdos287.Scheme20MandatoryPin

/-!
# Scheme 21: Positive-Exponent Prime Bands `(M^θ, M^φ]`

Round 4 (Direction R4-A) formalization for Erdős Problem #287 (`Project522`).

This module formalizes the exact structural, `p`-adic, coupling, parity, and
quantitative mass-budget / entropy-obstruction results for positive-exponent
prime bands `(M^θ, M^φ]`:

1. **General `v_p`-stratified denominator clearing** (`vpLayer`, `vpLayer_mass_decomp`,
   `vpLayer_clear_denom`, `vpLayer_tail_regular`, `vpLayer_top_zero_mod_p`,
   `vpLayer_layer_congruence`): extends `Scheme18Global.two_layer_carry` from `r = 2`
   (`p > M^(1/3)`) to arbitrary `r ≥ 1` (`M < p^(r+1)`).
2. **Complete residue system single-omission lemma** (`single_omission_of_consecutive_ge_p`):
   whenever a cofactor interval contains `p` consecutive integers, any target residue
   in `ZMod p` can be achieved by omitting at most `1` element coprime to `p`.
3. **High-band disjointness vs. medium-band coupling** (`high_band_rows_disjoint`,
   `high_band_no_vp2`, `medium_band_vp2_disjoint_other`, `two_prime_shared_mass_le`).
4. **Parity gap-≤2 construction** (`even_omissions_no_adjacent`,
   `even_omissions_mass_le`, `even_omissions_union_mass_le`): omitting purely even
   multiples preserves all odd integers, guarantees no two consecutive omissions, and
   gives an explicit upper bound on total omitted mass.
5. **Mass budget, Mertens interface, DSH interface, and entropy obstruction**
   (`band_row_mass_le_mertens`, `single_row_k_mass_le`, `dsh_mass_obstruction_bound`,
   `constraint_bits_le_card_mul_log`, `entropy_dominates_constraint_bits`,
   `high_band_omission_strict_lt_budget`, `gap_two_pair_mass_lb`).

All external analytic inputs (such as Mertens bounds or the Dias da Silva–Hamidoune
restricted sumset theorem) are passed as explicit theorem hypotheses with no
additional assumptions added to Lean's kernel.
-/

namespace Erdos287.Scheme21PowerBand

open Finset Real Scheme4 Scheme14 Scheme17Hyper Scheme18Global Scheme19Row
open scoped Classical
noncomputable section

set_option maxHeartbeats 900000

variable {A : Finset ℕ} {L M p q r s t : ℕ}

/-! ## Part 1: General `v_p`-Stratified Denominator Clearing -/

/-- Exact `v_p = t` cofactor layer: `{k ∈ ℕ : p ∤ k ∧ k * p^t ∈ A}`. -/
def vpLayer (A : Finset ℕ) (p t : ℕ) : Finset ℕ :=
  off (cofactorSet A (p ^ t)) p

/-- The `t = 1` layer coincides with `Scheme18Global.firstLayer`. -/
theorem vpLayer_one_eq_firstLayer (A : Finset ℕ) (p : ℕ) :
    vpLayer A p 1 = firstLayer A p := by
  simp [vpLayer, firstLayer]

/-- When `M < p^3`, the `t = 2` layer coincides with `Scheme18Global.secondLayer`. -/
theorem vpLayer_two_eq_secondLayer (hp : 0 < p) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p ^ 3) :
    vpLayer A p 2 = secondLayer A p := by
  unfold vpLayer off secondLayer
  exact filter_eq_self.mpr fun k hk => layer_units hp inside small k hk

/-- Every element of `vpLayer A p t` is coprime to `p` (not divisible by `p`). -/
theorem vpLayer_not_dvd (hp : 0 < p) {k : ℕ} (hk : k ∈ vpLayer A p t) : ¬ p ∣ k := by
  have _ := hp
  exact (mem_filter.mp hk).2

/-- When `M < p^t`, the `v_p = t` layer is empty. -/
theorem vpLayer_empty_of_gt (hp : 0 < p) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (hgt : M < p ^ t) :
    vpLayer A p t = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro k hk
  have hmem : k * p ^ t ∈ A :=
    (mem_cofactorSet (pow_pos hp t)).mp (mem_filter.mp hk).1
  obtain ⟨hpos, hle⟩ := inside _ hmem
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have hge : p ^ t ≤ k * p ^ t := by simpa using Nat.mul_le_mul_right (p ^ t) hkpos
  exact hgt.not_ge (hge.trans hle)

/-- Image of `vpLayer A p t` under `k ↦ k * p^t` equals the exact `v_p = t` slice of `A`. -/
theorem vpLayer_image_eq_filter (hp : 0 < p) (A : Finset ℕ) (t : ℕ) :
    (vpLayer A p t).image (· * p ^ t) =
      A.filter (fun n => p ^ t ∣ n ∧ ¬ p ^ (t + 1) ∣ n) := by
  ext n
  constructor
  · intro hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨hk_cof, hk_ndvd⟩ := mem_filter.mp hk
    have hmem : k * p ^ t ∈ A := (mem_cofactorSet (pow_pos hp t)).mp hk_cof
    refine mem_filter.mpr ⟨hmem, dvd_mul_left _ _, ?_⟩
    intro hdvd
    apply hk_ndvd
    rw [pow_succ'] at hdvd
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hp t)).mp hdvd
  · intro hn
    obtain ⟨hmem, hd1, hd2⟩ := mem_filter.mp hn
    refine mem_image.mpr ⟨n / p ^ t, ?_, Nat.div_mul_cancel hd1⟩
    refine mem_filter.mpr ⟨(mem_cofactorSet (pow_pos hp t)).mpr ?_, ?_⟩
    · rwa [Nat.div_mul_cancel hd1]
    · intro hp_dvd
      apply hd2
      rw [pow_succ', ← Nat.div_mul_cancel hd1]
      exact Nat.mul_dvd_mul_right hp_dvd (p ^ t)

/-- The scaled reciprocal mass of `vpLayer A p t` equals the mass of the `v_p = t` slice of `A`. -/
theorem vpLayer_mass_eq_slice (hp : 0 < p) (A : Finset ℕ) (t : ℕ) :
    mass (vpLayer A p t) / (p : ℚ) ^ t =
      mass (A.filter (fun n => p ^ t ∣ n ∧ ¬ p ^ (t + 1) ∣ n)) := by
  rw [← vpLayer_image_eq_filter hp A t, mass, mass, sum_image, sum_div]
  · refine sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, ← mul_inv, Nat.cast_mul, Nat.cast_pow]
  · intro i _ j _ heq
    exact Nat.mul_right_cancel (pow_pos hp t) heq

/-- Helper: inductive telescoping decomposition of `A` into `off A p` and `v_p = 1..r` slices. -/
theorem vp_slice_sum (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p ^ (r + 1)) :
    (∑ t ∈ Icc 1 r, mass (vpLayer A p t) / (p : ℚ) ^ t) + mass (off A p) = mass A := by
  have hdisj : Set.PairwiseDisjoint (↑(Icc 1 r) : Set ℕ)
      (fun t => A.filter (fun n => p ^ t ∣ n ∧ ¬ p ^ (t + 1) ∣ n)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨_, h1d, h1n⟩ := mem_filter.mp hn₁
    obtain ⟨_, h2d, h2n⟩ := mem_filter.mp hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1n ((Nat.pow_dvd_pow p (Nat.succ_le_of_lt hlt)).trans h2d)
    · exact h2n ((Nat.pow_dvd_pow p (Nat.succ_le_of_lt hgt)).trans h1d)
  have hU_eq : (Icc 1 r).biUnion (fun t => A.filter (fun n => p ^ t ∣ n ∧ ¬ p ^ (t + 1) ∣ n)) =
      A.filter (p ∣ ·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨t, ht, hnt⟩ := mem_biUnion.mp hn
      obtain ⟨hA, hd, _⟩ := mem_filter.mp hnt
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      exact mem_filter.mpr ⟨hA, (by simpa using Nat.pow_dvd_pow p ht1 : p ∣ p ^ t).trans hd⟩
    · intro hn
      obtain ⟨hA, hdvd⟩ := mem_filter.mp hn
      obtain ⟨hpos, hle⟩ := inside n hA
      have : Fact p.Prime := ⟨hp⟩
      have hne0 : n ≠ 0 := hpos.ne'
      let v := padicValNat p n
      have hv_ge1 : 1 ≤ v := by
        have h : p ^ 1 ∣ n := by simpa using hdvd
        exact (padicValNat_dvd_iff_le hne0).mp h
      have hv_le_r : v ≤ r := by
        by_contra hnot
        have hge : r + 1 ≤ v := by omega
        have hdv : p ^ (r + 1) ∣ n := (padicValNat_dvd_iff_le hne0).mpr hge
        exact small.not_ge ((Nat.le_of_dvd hpos hdv).trans hle)
      refine mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv_ge1, hv_le_r⟩, mem_filter.mpr ⟨hA, ?_, ?_⟩⟩
      · exact (padicValNat_dvd_iff_le hne0).mpr le_rfl
      · intro hnext
        have := (padicValNat_dvd_iff_le hne0).mp hnext
        omega
  have hsum : (∑ t ∈ Icc 1 r, mass (vpLayer A p t) / (p : ℚ) ^ t) =
      mass (A.filter (p ∣ ·)) := by
    rw [← hU_eq, mass, sum_biUnion hdisj]
    exact sum_congr rfl fun t _ => vpLayer_mass_eq_slice hp.pos A t
  rw [hsum]
  exact sum_filter_add_sum_filter_not A (p ∣ ·) (fun n => ((n : ℚ))⁻¹)

/-- Exact `v_p`-stratified denominator-clearing identity:
`∑_{t=1}^r p^(r-t) R(L_t) = p^r (1 - R(L_0))`. -/
theorem vpLayer_clear_denom (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p ^ (r + 1)) (one : mass A = 1) :
    (∑ t ∈ Icc 1 r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) =
      (p : ℚ) ^ r * (1 - mass (off A p)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdec := vp_slice_sum hp inside small
  rw [one] at hdec
  have hsub : (∑ t ∈ Icc 1 r, mass (vpLayer A p t) / (p : ℚ) ^ t) = 1 - mass (off A p) :=
    eq_sub_of_add_eq hdec
  rw [← hsub, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htr : t ≤ r := (mem_Icc.mp ht).2
  have hpow : (p : ℚ) ^ r = (p : ℚ) ^ (r - t) * (p : ℚ) ^ t := by
    rw [← pow_add, Nat.sub_add_cancel htr]
  rw [hpow]
  field_simp

/-- Exact tail `p`-adic regularity for every cutoff `1 ≤ s ≤ r`:
the normalized tail `∑_{t=s}^r p^(r-t) R(L_t) / p^(r-s+1)` is `p`-regular. -/
theorem vpLayer_tail_regular (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p ^ (r + 1)) (one : mass A = 1) (hs : s ∈ Icc 1 r) :
    Regular p
      ((∑ t ∈ Icc s r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) / (p : ℚ) ^ (r - s + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨hs1, hsr⟩ := mem_Icc.mp hs
  have hclear := vpLayer_clear_denom hp inside small one
  have hsplit : Icc 1 (s - 1) ∪ Icc s r = Icc 1 r := by
    ext t
    simp only [mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc 1 (s - 1)) (Icc s r) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_Icc.mp h2).1
    omega
  rw [← hsplit, sum_union hdisj] at hclear
  have htail_eq :
      (∑ t ∈ Icc s r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) / (p : ℚ) ^ (r - s + 1) =
        (p : ℚ) ^ (s - 1) * (1 - mass (off A p)) -
          ∑ t ∈ Icc 1 (s - 1), (p : ℚ) ^ (s - 1 - t) * mass (vpLayer A p t) := by
    have h1 : (∑ t ∈ Icc s r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) =
        (p : ℚ) ^ r * (1 - mass (off A p)) -
          ∑ t ∈ Icc 1 (s - 1), (p : ℚ) ^ (r - t) * mass (vpLayer A p t) := by
      linarith
    rw [h1, sub_div]
    congr 1
    · have hexp : r = (s - 1) + (r - s + 1) := by omega
      have hpow_r : (p : ℚ) ^ r = (p : ℚ) ^ (s - 1) * (p : ℚ) ^ (r - s + 1) := by
        rw [← pow_add, ← hexp]
      rw [hpow_r]
      field_simp
    · rw [sum_div]
      refine sum_congr rfl fun t ht => ?_
      have hts : t ≤ s - 1 := (mem_Icc.mp ht).2
      have hexp : r - t = (s - 1 - t) + (r - s + 1) := by omega
      have hpow_rt : (p : ℚ) ^ (r - t) = (p : ℚ) ^ (s - 1 - t) * (p : ℚ) ^ (r - s + 1) := by
        rw [← pow_add, ← hexp]
      rw [hpow_rt]
      field_simp
  rw [htail_eq]
  have hreg_off : Regular p (mass (off A p)) :=
    (normalized_mass hp (fun _ hn => (mem_filter.mp hn).2)).1
  have hreg_one : Regular p 1 := by simpa using regular_nat hp 1
  have hreg_lhs : Regular p ((p : ℚ) ^ (s - 1) * (1 - mass (off A p))) := by
    have hpow_reg : Regular p ((p : ℚ) ^ (s - 1)) := by
      simpa [Nat.cast_pow] using regular_nat hp (p ^ (s - 1))
    exact Regular.mul hp hpow_reg (Regular.sub hp hreg_one hreg_off)
  have hreg_sum : ∀ T : Finset ℕ,
      (∀ t ∈ T, Regular p ((p : ℚ) ^ (s - 1 - t) * mass (vpLayer A p t))) →
      Regular p (∑ t ∈ T, (p : ℚ) ^ (s - 1 - t) * mass (vpLayer A p t)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simpa using regular_nat hp 0
    | @insert a T ha ih =>
      rw [sum_insert ha]
      exact Regular.add hp (hT a (mem_insert_self a T))
        (ih fun t ht => hT t (mem_insert_of_mem ht))
  refine Regular.sub hp hreg_lhs (hreg_sum _ fun t _ => ?_)
  have hpow_reg : Regular p ((p : ℚ) ^ (s - 1 - t)) := by
    simpa [Nat.cast_pow] using regular_nat hp (p ^ (s - 1 - t))
  have hlayer_reg : Regular p (mass (vpLayer A p t)) :=
    (normalized_mass hp (fun _ hk => vpLayer_not_dvd hp.pos hk)).1
  exact Regular.mul hp hpow_reg hlayer_reg

/-- Top-layer congruence: for any `r ≥ 1` with `M < p^(r+1)`, the top layer
`vpLayer A p r` has reciprocal sum `0` in `ZMod p`. -/
theorem vpLayer_top_zero_mod_p (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (hr : 1 ≤ r) (small : M < p ^ (r + 1)) (one : mass A = 1) :
    (∑ k ∈ vpLayer A p r, (k : ZMod p)⁻¹) = 0 := by
  have hreg := vpLayer_tail_regular hp inside small one (mem_Icc.mpr ⟨hr, le_rfl⟩)
  have hsimp :
      (∑ t ∈ Icc r r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) / (p : ℚ) ^ (r - r + 1) =
        mass (vpLayer A p r) / (p : ℚ) := by
    simp
  rw [hsimp] at hreg
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← (normalized_mass hp (fun _ hk => vpLayer_not_dvd hp.pos hk)).2]
  convert residue_p_mul hp hreg using 2
  rw [mul_div_cancel₀ _ hp0]

/-- General layer carry congruence for any `1 ≤ s < r`:
`∑_{j ∈ L_s} j⁻¹ = -residue p (C_{s+1} / p)` in `ZMod p`, where `C_{s+1}` is the normalized
tail `∑_{t=s+1}^r p^(r-t) R(L_t) / p^(r-(s+1))`. -/
theorem vpLayer_layer_congruence (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p ^ (r + 1)) (one : mass A = 1) (hs1 : 1 ≤ s) (hsr : s < r) :
    let tail := (∑ t ∈ Icc (s + 1) r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) /
      (p : ℚ) ^ (r - s)
    Regular p tail ∧
    (∑ j ∈ vpLayer A p s, (j : ZMod p)⁻¹) = -residue p tail := by
  intro tail
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have htail_reg : Regular p tail := by
    have h := vpLayer_tail_regular hp inside small one
      (mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt hsr⟩)
    convert h using 2
    have : r - (s + 1) + 1 = r - s := by omega
    rw [this]
  have hs_reg := vpLayer_tail_regular hp inside small one (mem_Icc.mpr ⟨hs1, hsr.le⟩)
  have hsplit :
      (∑ t ∈ Icc s r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) / (p : ℚ) ^ (r - s + 1) =
        (mass (vpLayer A p s) + tail) / (p : ℚ) := by
    have hins : Icc s r = insert s (Icc (s + 1) r) := by
      ext t
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : s ∉ Icc (s + 1) r := by simp
    rw [hins, sum_insert hnot, pow_succ', add_div]
    have hleft :
        (p : ℚ) ^ (r - s) * mass (vpLayer A p s) / ((p : ℚ) * (p : ℚ) ^ (r - s)) =
          mass (vpLayer A p s) / (p : ℚ) := by
      rw [mul_comm ((p : ℚ)) _, mul_div_mul_left _ _ (pow_ne_zero _ hp0)]
    have hright :
        (∑ t ∈ Icc (s + 1) r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) /
          ((p : ℚ) * (p : ℚ) ^ (r - s)) = tail / (p : ℚ) := by
      dsimp only [tail]
      rw [div_div, mul_comm]
    rw [hleft, hright, ← add_div]
  rw [hsplit] at hs_reg
  refine ⟨htail_reg, ?_⟩
  obtain ⟨hlayer_reg, hlayer_res⟩ :=
    normalized_mass hp (fun _ hk => vpLayer_not_dvd hp.pos hk)
  rw [← hlayer_res, eq_neg_iff_add_eq_zero, ← residue_add hp hlayer_reg htail_reg]
  have hmul_eq : mass (vpLayer A p s) + tail = (p : ℚ) * ((mass (vpLayer A p s) + tail) / (p : ℚ)) := by
    rw [mul_div_cancel₀ _ hp0]
  rw [hmul_eq]
  exact residue_p_mul hp hs_reg

/-! ## Part 2: Complete Residue System Single-Omission Lemma -/

/-- If `a` is such that `[a, a + p - 1]` consists of `p` consecutive integers, then for any
nonzero target `c : ZMod p`, there exists `k ∈ Ico a (a + p)` with `¬ p ∣ k` and
`(k : ZMod p)⁻¹ = c`. -/
theorem exists_inv_eq_in_consecutive (hp : p.Prime) (a : ℕ) {c : ZMod p} (hc : c ≠ 0) :
    ∃ k ∈ Ico a (a + p), ¬ p ∣ k ∧ (k : ZMod p)⁻¹ = c := by
  have : Fact p.Prime := ⟨hp⟩
  let r0 : ℕ := (c⁻¹).val
  have hr0_lt : r0 < p := ZMod.val_lt c⁻¹
  have hr0_cast : (r0 : ZMod p) = c⁻¹ := ZMod.natCast_zmod_val c⁻¹
  let d : ℕ := (r0 + p - a % p) % p
  have hd_lt : d < p := Nat.mod_lt _ hp.pos
  let k : ℕ := a + d
  have hmod : k % p = r0 := by
    have ha_lt : a % p < p := Nat.mod_lt _ hp.pos
    have hstep1 : (a + d) % p = (a % p + d) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hd_lt]
    have hstep2 : (a % p + d) % p = (a % p + (r0 + p - a % p)) % p := by
      rw [Nat.add_mod (a % p) d p, show d % p = (r0 + p - a % p) % p from Nat.mod_mod _ _,
        ← Nat.add_mod]
    rw [hstep1, hstep2, show a % p + (r0 + p - a % p) = r0 + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr0_lt]
  have hk_cast : (k : ZMod p) = c⁻¹ := by
    rw [← ZMod.natCast_mod, hmod, hr0_cast]
  refine ⟨k, mem_Ico.mpr ⟨Nat.le_add_right a d, by omega⟩, ?_, ?_⟩
  · intro hdvd
    have hzero : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hdvd
    rw [hk_cast] at hzero
    exact inv_ne_zero hc hzero
  · rw [hk_cast, inv_inv]

/-- Single-omission feasibility: if a cofactor interval `Icc l b` has length `b + 1 - l ≥ p`
(with `p ≥ 3` prime), then for ANY target `c : ZMod p` there exists an omission set
`T ⊆ (Icc l b).filter (¬ p ∣ ·)` of size `≤ 1` leaving a nonempty set whose reciprocal sum
equals `c` shifted from the full sum. -/
theorem single_omission_of_consecutive_ge_p (hp : p.Prime) (hp3 : 3 ≤ p)
    {l b : ℕ} (hlen : l + p ≤ b + 1) (c : ZMod p) :
    let J := (Icc l b).filter (fun k => ¬ p ∣ k)
    ∃ T ⊆ J, T.card ≤ 1 ∧ (J \ T).Nonempty ∧
      (∑ k ∈ J \ T, (k : ZMod p)⁻¹) = (∑ k ∈ J, (k : ZMod p)⁻¹) - c := by
  intro J
  by_cases hc : c = 0
  · refine ⟨∅, empty_subset _, by simp, ?_, by simp [hc]⟩
    obtain ⟨k, hk_ico, hk_ndvd, _⟩ := exists_inv_eq_in_consecutive hp l (c := (1 : ZMod p))
      (by have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero)
    refine ⟨k, ?_⟩
    simp only [sdiff_empty]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hk_ico).1, by
      have := (mem_Ico.mp hk_ico).2; omega⟩, hk_ndvd⟩
  · obtain ⟨k, hk_ico, hk_ndvd, hk_inv⟩ := exists_inv_eq_in_consecutive hp l hc
    have hk_mem : k ∈ J := mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hk_ico).1, by
      have := (mem_Ico.mp hk_ico).2; omega⟩, hk_ndvd⟩
    refine ⟨{k}, singleton_subset_iff.mpr hk_mem, by simp, ?_, ?_⟩
    · have : Fact p.Prime := ⟨hp⟩
      have hne_c2 : (1 : ZMod p) ≠ 0 := one_ne_zero
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have := Nat.le_of_dvd (by decide) hd
        omega
      obtain ⟨k₁, h1_ico, h1_ndvd, h1_inv⟩ := exists_inv_eq_in_consecutive hp l hne_c2
      obtain ⟨k₂, h2_ico, h2_ndvd, h2_inv⟩ := exists_inv_eq_in_consecutive hp l h2_ne
      have hk1 : k₁ ∈ J := mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp h1_ico).1, by
        have := (mem_Ico.mp h1_ico).2; omega⟩, h1_ndvd⟩
      have hk2 : k₂ ∈ J := mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp h2_ico).1, by
        have := (mem_Ico.mp h2_ico).2; omega⟩, h2_ndvd⟩
      by_cases h : k₁ = k
      · refine ⟨k₂, mem_sdiff.mpr ⟨hk2, fun hm => ?_⟩⟩
        rw [mem_singleton.mp hm] at h2_inv
        rw [h] at h1_inv
        have h12 : (1 : ZMod p) = 2 := h1_inv.symm.trans h2_inv
        have h10 : (1 : ZMod p) = 0 := by linear_combination -h12
        exact one_ne_zero h10
      · exact ⟨k₁, mem_sdiff.mpr ⟨hk1, by simp [h]⟩⟩
    · have hsum := sum_sdiff (singleton_subset_iff.mpr hk_mem) (f := fun j : ℕ => (j : ZMod p)⁻¹)
      rw [sum_singleton, hk_inv] at hsum
      exact eq_sub_of_add_eq hsum

/-! ## Part 3: High-Band Disjointness & Medium-Band Coupling -/

/-- On `(√M, M]`, two distinct prime rows are completely pairwise disjoint:
no `n ∈ (L, M]` can be divisible by both `p` and `q`. -/
theorem high_band_rows_disjoint (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hph : M.sqrt < p) (hqh : M.sqrt < q) :
    Disjoint ((Ioc L M).filter (p ∣ ·)) ((Ioc L M).filter (q ∣ ·)) := by
  rw [Finset.disjoint_left]
  intro n hnp hnq
  obtain ⟨hni, hdp⟩ := mem_filter.mp hnp
  obtain ⟨_, hdq⟩ := mem_filter.mp hnq
  obtain ⟨hl, hm⟩ := mem_Ioc.mp hni
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le L) hl
  exact hne (large_prime_divisor_unique hpos hm hp hq
    (by rw [sq]; exact Nat.sqrt_lt.mp hph)
    (by rw [sq]; exact Nat.sqrt_lt.mp hqh) hdp hdq)

/-- On `(√M, M]`, no integer `n ∈ (L, M]` is divisible by `p^2` (so only `v_p = 1` occurs). -/
theorem high_band_no_vp2 (hph : M.sqrt < p) {n : ℕ} (hn : n ∈ Ioc L M) :
    ¬ p ^ 2 ∣ n := by
  obtain ⟨hl, hm⟩ := mem_Ioc.mp hn
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le L) hl
  intro hdvd
  have hlt : M < p ^ 2 := by rw [sq]; exact Nat.sqrt_lt.mp hph
  exact hlt.not_ge ((Nat.le_of_dvd hpos hdvd).trans hm)

/-- On the medium-and-high band `p, q > M^(1/3)`, the `v_p = 2` layer of `p` shares
NO element with any other prime `q` in the band (`M < p^2 * q`). -/
theorem medium_band_vp2_disjoint_other (hpu : M < p ^ 3) (hqu : M < q ^ 3)
    {n : ℕ} (hn : n ∈ Ioc L M) :
    ¬ (p ^ 2 * q ∣ n) := by
  obtain ⟨hl, hm⟩ := mem_Ioc.mp hn
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le L) hl
  intro hdvd
  exact (tier_no_square_link hpu hqu).not_ge ((Nat.le_of_dvd hpos hdvd).trans hm)

/-- Exact two-prime shared reciprocal mass upper bound: every `n ∈ (L, M]` divisible by
distinct primes `p, q` lies in the image `(Icc (L/(pq)+1) (M/(pq))).image (· * (p*q))`. -/
theorem two_prime_shared_mass_le (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (L M : ℕ) :
    reciprocalMass ((Ioc L M).filter (fun n => p ∣ n ∧ q ∣ n)) ≤
      ∑ k ∈ Icc (L / (p * q) + 1) (M / (p * q)), (1 : ℝ) / ((k * (p * q) : ℕ) : ℝ) := by
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hsub : (Ioc L M).filter (fun n => p ∣ n ∧ q ∣ n) ⊆
      (Icc (L / (p * q) + 1) (M / (p * q))).image (· * (p * q)) := by
    intro n hn
    obtain ⟨hni, hdp, hdq⟩ := mem_filter.mp hn
    obtain ⟨hl, hm⟩ := mem_Ioc.mp hni
    have hd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
    refine mem_image.mpr ⟨n / (p * q), mem_Icc.mpr ⟨?_, Nat.div_le_div_right hm⟩,
      Nat.div_mul_cancel hd⟩
    have hlt : L / (p * q) < n / (p * q) := by
      rw [Nat.div_lt_iff_lt_mul hpq_pos, Nat.div_mul_cancel hd]
      exact hl
    omega
  calc
    reciprocalMass ((Ioc L M).filter (fun n => p ∣ n ∧ q ∣ n))
        ≤ reciprocalMass ((Icc (L / (p * q) + 1) (M / (p * q))).image (· * (p * q))) := by
          unfold reciprocalMass
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Icc (L / (p * q) + 1) (M / (p * q)), (1 : ℝ) / ((k * (p * q) : ℕ) : ℝ) := by
          unfold reciprocalMass
          rw [sum_image]
          intro i _ j _ heq
          exact Nat.mul_right_cancel hpq_pos heq

/-! ## Part 4: Parity Gap-≤2 Construction (Zero Adjacent Omissions) -/

/-- The Parity Trick: if an omitted set `O` contains only even integers, then NO two
consecutive integers can both be omitted! -/
theorem even_omissions_no_adjacent {O : Finset ℕ} (heven : ∀ n ∈ O, 2 ∣ n)
    {n : ℕ} (hn : n ∈ O) :
    n + 1 ∉ O := by
  intro hnext
  have h1 := heven n hn
  have h2 := heven (n + 1) hnext
  have hd : 2 ∣ 1 := by
    have := Nat.dvd_sub h2 h1
    simp at this
  omega

/-- Consequence for the retained set `Ioc L M \ O`: every missing element inside `(L, M]`
has its immediate successor (if `≤ M`) and predecessor (if `> L`) retained, so no gap ≥ 3
can occur anywhere in `Ioc L M \ O`. -/
theorem even_omissions_keep_neighbors {O : Finset ℕ} (heven : ∀ n ∈ O, 2 ∣ n)
    {n : ℕ} (hn : n ∈ O) :
    (n + 1 ∈ Ioc L M → n + 1 ∈ Ioc L M \ O) ∧
    (n - 1 ∈ Ioc L M → 1 ≤ n → n - 1 ∈ Ioc L M \ O) := by
  constructor
  · intro hm
    exact mem_sdiff.mpr ⟨hm, even_omissions_no_adjacent heven hn⟩
  · intro hm hn1
    refine mem_sdiff.mpr ⟨hm, fun hprev => ?_⟩
    have := even_omissions_no_adjacent heven hprev
    rw [Nat.sub_add_cancel hn1] at this
    exact this hn

/-- Reciprocal mass of omitting a set `T` of cofactors on row `p` inside `(L, M]`
is bounded above by `T.card / (L + 1)`. -/
theorem row_omission_mass_le {p : ℕ} {T : Finset ℕ} (hp : 0 < p)
    (hT : T ⊆ Icc (L / p + 1) (M / p)) :
    reciprocalMass (T.image (· * p)) ≤ (T.card : ℝ) / ((L + 1 : ℕ) : ℝ) := by
  unfold reciprocalMass
  rw [sum_image (fun i _ j _ heq => Nat.mul_right_cancel hp heq)]
  calc
    ∑ j ∈ T, (1 : ℝ) / ((j * p : ℕ) : ℝ)
        ≤ ∑ _j ∈ T, (1 : ℝ) / ((L + 1 : ℕ) : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          have hlo : L / p + 1 ≤ j := (mem_Icc.mp (hT hj)).1
          have hgt : L < j * p := by
            have := Nat.lt_mul_div_succ L hp
            calc
              L < p * (L / p + 1) := this
              _ = (L / p + 1) * p := mul_comm _ _
              _ ≤ j * p := Nat.mul_le_mul_right p hlo
          have hge : L + 1 ≤ j * p := Nat.succ_le_of_lt hgt
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
    _ = (T.card : ℝ) / ((L + 1 : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]

/-- Subadditivity of `reciprocalMass` over finite unions. -/
theorem reciprocalMass_union_le (S T : Finset ℕ) :
    reciprocalMass (S ∪ T) ≤ reciprocalMass S + reciprocalMass T := by
  unfold reciprocalMass
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := fun n => (1 : ℝ) / (n : ℝ))
  have hi : 0 ≤ ∑ n ∈ S ∩ T, (1 : ℝ) / (n : ℝ) := sum_nonneg fun _ _ => by positivity
  linarith

/-- Subadditivity of `reciprocalMass` over indexed finite unions. -/
theorem reciprocalMass_biUnion_le {ι : Type*} (S : Finset ι) (f : ι → Finset ℕ) :
    reciprocalMass (S.biUnion f) ≤ ∑ i ∈ S, reciprocalMass (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [reciprocalMass]
  | @insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (reciprocalMass_union_le (f a) (S.biUnion f)).trans (by linarith)

/-- Simultaneous parity construction across any finite set of primes `P`:
omitting even-cofactor subsets `T p` guarantees no adjacent omissions and total
omitted mass at most `(∑ p ∈ P, (T p).card) / (L + 1)`. -/
theorem even_omissions_union_mass_le {P : Finset ℕ} {T : ℕ → Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p)
    (hsub : ∀ p ∈ P, T p ⊆ Icc (L / p + 1) (M / p))
    (heven : ∀ p ∈ P, ∀ j ∈ T p, 2 ∣ j) :
    let O := P.biUnion (fun p => (T p).image (· * p))
    (∀ n ∈ O, n + 1 ∉ O) ∧
    reciprocalMass O ≤ (∑ p ∈ P, ((T p).card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
  intro O
  have hO_even : ∀ n ∈ O, 2 ∣ n := by
    intro n hn
    obtain ⟨p, hp, hnp⟩ := mem_biUnion.mp hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hnp
    exact dvd_mul_of_dvd_left (heven p hp j hj) p
  refine ⟨fun n hn => even_omissions_no_adjacent hO_even hn, ?_⟩
  calc
    reciprocalMass O
        ≤ ∑ p ∈ P, reciprocalMass ((T p).image (· * p)) := reciprocalMass_biUnion_le _ _
    _ ≤ ∑ p ∈ P, ((T p).card : ℝ) / ((L + 1 : ℕ) : ℝ) :=
          sum_le_sum fun p hp => row_omission_mass_le (hpos p hp) (hsub p hp)
    _ = (∑ p ∈ P, ((T p).card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
          rw [sum_div]

/-! ## Part 5: Mass Budget, Mertens/DSH Interfaces & Entropy Obstruction -/

/-- Elementary row-mass factorization: total reciprocal mass of row `p` factors out `1 / p`. -/
theorem row_mass_factor (p L M : ℕ) :
    (∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / ((j * p : ℕ) : ℝ)) =
      (1 / (p : ℝ)) * ∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / (j : ℝ) := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, one_div_mul_one_div, mul_comm]

/-- Elementary upper bound on the harmonic sum over `[L/p + 1, M/p]`:
bounded by `(M / p - L / p) / (L / p + 1)`. -/
theorem cofactor_harmonic_le (L M p : ℕ) :
    (∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / (j : ℝ)) ≤
      ((M / p - L / p : ℕ) : ℝ) / ((L / p + 1 : ℕ) : ℝ) := by
  calc
    ∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / (j : ℝ)
        ≤ ∑ _j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / ((L / p + 1 : ℕ) : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Icc.mp hj).1)
    _ = ((Icc (L / p + 1) (M / p)).card : ℝ) / ((L / p + 1 : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ = ((M / p - L / p : ℕ) : ℝ) / ((L / p + 1 : ℕ) : ℝ) := by
          congr 2
          rw [Nat.card_Icc]
          omega

/-- Mertens-type band mass upper bound interface (zero axioms: takes `hmert` and `hrow`
explicitly as hypotheses). -/
theorem band_row_mass_le_mertens {P : Finset ℕ} {mertensUB C : ℝ}
    (hC : 0 ≤ C)
    (hmert : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ mertensUB)
    (hrow : ∀ p ∈ P, (∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / (j : ℝ)) ≤ C) :
    (∑ p ∈ P, ∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / ((j * p : ℕ) : ℝ)) ≤
      C * mertensUB := by
  calc
    ∑ p ∈ P, ∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / ((j * p : ℕ) : ℝ)
        = ∑ p ∈ P, (1 / (p : ℝ)) * ∑ j ∈ Icc (L / p + 1) (M / p), (1 : ℝ) / (j : ℝ) :=
          sum_congr rfl fun p _ => row_mass_factor p L M
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) * C :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hrow p hp) (by positivity)
    _ = C * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
          rw [← sum_mul, mul_comm]
    _ ≤ C * mertensUB := mul_le_mul_of_nonneg_left hmert hC

/-- Constant-cardinality forced-mass obstruction: if each prime `p ∈ P` admits a valid
omission of size `≤ K`, total forced mass is at most `(K * P.card) / (L + 1)`. -/
theorem single_row_const_k_mass_le {P : Finset ℕ} {T : ℕ → Finset ℕ} {K : ℕ}
    (hpos : ∀ p ∈ P, 0 < p)
    (hsub : ∀ p ∈ P, T p ⊆ Icc (L / p + 1) (M / p))
    (hcard : ∀ p ∈ P, (T p).card ≤ K) :
    reciprocalMass (P.biUnion (fun p => (T p).image (· * p))) ≤
      ((K : ℝ) * (P.card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
  calc
    reciprocalMass (P.biUnion (fun p => (T p).image (· * p)))
        ≤ ∑ p ∈ P, reciprocalMass ((T p).image (· * p)) := reciprocalMass_biUnion_le _ _
    _ ≤ ∑ p ∈ P, ((T p).card : ℝ) / ((L + 1 : ℕ) : ℝ) :=
          sum_le_sum fun p hp => row_omission_mass_le (hpos p hp) (hsub p hp)
    _ ≤ ∑ _p ∈ P, (K : ℝ) / ((L + 1 : ℕ) : ℝ) :=
          sum_le_sum fun p hp =>
            div_le_div_of_nonneg_right (by exact_mod_cast hcard p hp) (by positivity)
    _ = ((K : ℝ) * (P.card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_div_assoc', mul_comm]

/-- Dias da Silva–Hamidoune (DSH) band-mass obstruction inequality (explicit hypothesis
interface, zero axioms): if each prime `p ∈ P` admits an omission of size
`≤ 2 * p / m(p) + 1`, the total forced mass across `P` is bounded by
`(2 * ∑ p/m(p) + P.card) / (L + 1)`. -/
theorem dsh_band_mass_obstruction {P : Finset ℕ} {T : ℕ → Finset ℕ} {m : ℕ → ℝ}
    (hpos : ∀ p ∈ P, 0 < p)
    (hsub : ∀ p ∈ P, T p ⊆ Icc (L / p + 1) (M / p))
    (hdsh : ∀ p ∈ P, ((T p).card : ℝ) ≤ 2 * (p : ℝ) / m p + 1) :
    reciprocalMass (P.biUnion (fun p => (T p).image (· * p))) ≤
      (2 * (∑ p ∈ P, (p : ℝ) / m p) + (P.card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
  calc
    reciprocalMass (P.biUnion (fun p => (T p).image (· * p)))
        ≤ ∑ p ∈ P, reciprocalMass ((T p).image (· * p)) := reciprocalMass_biUnion_le _ _
    _ ≤ ∑ p ∈ P, ((T p).card : ℝ) / ((L + 1 : ℕ) : ℝ) :=
          sum_le_sum fun p hp => row_omission_mass_le (hpos p hp) (hsub p hp)
    _ ≤ ∑ p ∈ P, (2 * (p : ℝ) / m p + 1) / ((L + 1 : ℕ) : ℝ) :=
          sum_le_sum fun p hp => div_le_div_of_nonneg_right (hdsh p hp) (by positivity)
    _ = (∑ p ∈ P, (2 * (p : ℝ) / m p + 1)) / ((L + 1 : ℕ) : ℝ) := by
          rw [sum_div]
    _ = (2 * (∑ p ∈ P, (p : ℝ) / m p) + (P.card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
          congr 1
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
          congr 1
          exact sum_congr rfl fun p _ => by ring

/-- When `m p ≥ c * M / p` (uniformly over `p ∈ P`, e.g., `c = 1 - α`), the DSH
sum reduces directly to a sum of squares `∑ p^2 / (c * M * (L + 1))`. -/
theorem dsh_mass_le_sum_sq {P : Finset ℕ} {T : ℕ → Finset ℕ} {c : ℝ}
    (hc : 0 < c) (hM : 0 < M)
    (hpos : ∀ p ∈ P, 0 < p)
    (hsub : ∀ p ∈ P, T p ⊆ Icc (L / p + 1) (M / p))
    (hdsh : ∀ p ∈ P, ((T p).card : ℝ) ≤ 2 * (p : ℝ) / (c * (M : ℝ) / (p : ℝ)) + 1) :
    reciprocalMass (P.biUnion (fun p => (T p).image (· * p))) ≤
      ((2 / (c * (M : ℝ))) * (∑ p ∈ P, (p : ℝ) ^ 2) + (P.card : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
  have h := dsh_band_mass_obstruction (m := fun p => c * (M : ℝ) / (p : ℝ)) hpos hsub hdsh
  refine h.trans_eq ?_
  congr 1
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hcM : c * (M : ℝ) ≠ 0 := by positivity
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos p hp).ne'
  field_simp

/-- Entropy vs. `p`-adic constraint-bits bound:
across all primes `p ∈ P` with `2 ≤ p ≤ M`, the total modulus log
`∑_{p ∈ P} ⌊log_p M⌋ · ln p` (accounting for all `v_p`-layers `p^1, ..., p^{r(p)}`)
is bounded above by `|P| · ln M`. -/
theorem constraint_bits_le_card_mul_log {P : Finset ℕ} (hM : 1 ≤ M)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, (Nat.log p M : ℝ) * Real.log p) ≤ (P.card : ℝ) * Real.log M := by
  calc
    ∑ p ∈ P, (Nat.log p M : ℝ) * Real.log p
        ≤ ∑ _p ∈ P, Real.log M := by
          refine sum_le_sum fun p hp => ?_
          have hp1 : 1 < p := by have := hP p hp; omega
          have hpow : p ^ Nat.log p M ≤ M := Nat.pow_log_le_self p (by omega)
          have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p M : ℕ) : ℝ) := by
            have : 0 < p ^ Nat.log p M := Nat.pow_pos (by omega)
            exact_mod_cast this
          have hlog := Real.log_le_log hpow_pos
            (show ((p ^ Nat.log p M : ℕ) : ℝ) ≤ (M : ℝ) by exact_mod_cast hpow)
          simpa [Nat.cast_pow, Real.log_pow] using hlog
    _ = (P.card : ℝ) * Real.log M := by rw [sum_const, nsmul_eq_mul]

/-- If `|P| · ln M < H_bits`, the total `p`-adic constraint information across ALL
layers of ALL primes in `P` is strictly smaller than the gap-≤2 entropy `H_bits`. -/
theorem entropy_dominates_constraint_bits {P : Finset ℕ} {H_bits : ℝ} (hM : 1 ≤ M)
    (hP : ∀ p ∈ P, 2 ≤ p) (hdom : (P.card : ℝ) * Real.log M < H_bits) :
    (∑ p ∈ P, (Nat.log p M : ℝ) * Real.log p) < H_bits :=
  (constraint_bits_le_card_mul_log hM hP).trans_lt hdom

/-- Direct feasibility inequality against the global budget `B_max = R((L, M]) - 1`:
if the parity construction's omitted mass bound `(∑ |T p|) / (L + 1)` is strictly less than
`B_max`, then the constructed set strictly leaves positive remaining slack above `1`. -/
theorem parity_omission_leaves_positive_slack {P : Finset ℕ} {T : ℕ → Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p)
    (hsub : ∀ p ∈ P, T p ⊆ Icc (L / p + 1) (M / p))
    (heven : ∀ p ∈ P, ∀ j ∈ T p, 2 ∣ j)
    (hslack : (∑ p ∈ P, ((T p).card : ℝ)) / ((L + 1 : ℕ) : ℝ) < reciprocalMass (Ioc L M) - 1) :
    let O := P.biUnion (fun p => (T p).image (· * p))
    (∀ n ∈ O, n + 1 ∉ O) ∧
    1 < reciprocalMass (Ioc L M \ O) := by
  intro O
  have ⟨hnoadj, hmass⟩ := even_omissions_union_mass_le hpos hsub heven
  refine ⟨hnoadj, ?_⟩
  have hO_sub : O ⊆ Ioc L M := by
    intro n hn
    obtain ⟨p, hp, hnp⟩ := mem_biUnion.mp hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hnp
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hsub p hp hj)
    refine mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le (hpos p hp)).mp hhi⟩
    have := Nat.lt_mul_div_succ L (hpos p hp)
    calc
      L < p * (L / p + 1) := this
      _ = (L / p + 1) * p := mul_comm _ _
      _ ≤ j * p := Nat.mul_le_mul_right p hlo
  have hsdiff : reciprocalMass (Ioc L M \ O) = reciprocalMass (Ioc L M) - reciprocalMass O := by
    unfold reciprocalMass
    exact sum_sdiff_eq_sub hO_sub
  rw [hsdiff]
  linarith

/-- Lower bound on the reciprocal mass of any gap-≤2 subset `D ⊆ Ioc L M` containing `M`:
for every consecutive pair `{2k, 2k+1} ⊆ Ioc L M`, at least one element lies in `D`
and contributes at least `1 / (2k + 1)`. Summing over `k ∈ Icc a b` yields a strict
lower bound on `reciprocalMass D`. -/
theorem gap_two_pair_mass_lb {D : Finset ℕ} {a b : ℕ}
    (hgap : ∀ n ∈ Ioc L M, n + 1 ∈ Ioc L M → n ∈ D ∨ n + 1 ∈ D)
    (hrange : ∀ k ∈ Icc a b, 2 * k ∈ Ioc L M ∧ 2 * k + 1 ∈ Ioc L M) :
    (∑ k ∈ Icc a b, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ≤ reciprocalMass D := by
  let S := (Icc a b).image (fun k => if 2 * k + 1 ∈ D then 2 * k + 1 else 2 * k)
  have hS_sub : S ⊆ D := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨h1, h2⟩ := hrange k hk
    split_ifs with h
    · exact h
    · exact (hgap (2 * k) h1 h2).resolve_right h
  have hinj : Set.InjOn (fun k => if 2 * k + 1 ∈ D then 2 * k + 1 else 2 * k) (Icc a b) := by
    intro k₁ _ k₂ _ heq
    dsimp only at heq
    split_ifs at heq <;> omega
  calc
    ∑ k ∈ Icc a b, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Icc a b,
            (1 : ℝ) / ((if 2 * k + 1 ∈ D then 2 * k + 1 else 2 * k : ℕ) : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          split_ifs
          · exact le_rfl
          · have hpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
              have h1 := (mem_Ioc.mp (hrange k hk).1).1
              have : 0 < 2 * k := lt_of_le_of_lt (Nat.zero_le L) h1
              exact_mod_cast this
            exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.le_succ (2 * k))
    _ = reciprocalMass S := by
          unfold reciprocalMass
          rw [sum_image hinj]
    _ ≤ reciprocalMass D := by
          unfold reciprocalMass
          exact sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity

end
end Erdos287.Scheme21PowerBand
