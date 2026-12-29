import Erdos287.Scheme20AsymmetricSparsity
import Erdos287.Scheme19CoScale

/-!
# Scheme 20 Round 3 (MT1): Cosparse Cascade Pinning & Binomial Exception Exponent

This module formalizes three sets of results for Direction MT1:
1. Gap-≤2 neighbor forcing and pairwise-disjoint pin counting (reusing
   `Scheme4.neighbors_of_excluded_multiple` and `Scheme20Row.disjoint_sparse_neighbor_pins`),
   plus two-prime adjacent-omission clash exclusion.
2. Soundness of 1-hop, 2-hop, and 3-hop (`forcedOut`) cascade contradictions, and the
   exact two-prime resonance hyperbola identity.
3. The unordered-subset binomial bound `∑_{t=0}^r C(B, t) ≤ (e * B / r)^r` and the
   resulting strict unconditional improvement over Scheme 19's `co_exception_power`
   exponent: `|outsideRows A M| ≤ M ^ ((A - 1) / (6 * A) + ε)` for every `A ≥ 1` and
   `ε > 0` (reducing `1/6` to `0` at `A = 1`, and strictly below `1/6` for all `A ≥ 1`),
   alongside the fixed-`K` cascade cancellation inequality giving `exp (-K / (3 * A))`.
-/

namespace Erdos287.Scheme20Cascade

open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global Scheme19Row Scheme20Row
open scoped Classical

noncomputable section

/-! ## 1. Gap-≤2 Neighbor Forcing & Disjoint Pin Counting -/

/-- For any gap-≤2 exceptional set `A`, any missing interior integer `n` has both
immediate neighbors `n - 1` and `n + 1` in `A`. -/
theorem missing_point_neighbors_mem {A : Finset ℕ} (hA : IsExceptionalSet A)
    {n : ℕ} (hmin : A.min' hA.nonempty < n) (hmax : n < A.max' hA.nonempty)
    (hmiss : n ∉ A) :
    n - 1 ∈ A ∧ n + 1 ∈ A := by
  refine ⟨?_, (hA.gap_le_two n hmin.le hmax).resolve_left hmiss⟩
  have hprev := (hA.gap_le_two (n - 1) (by omega) (by omega)).resolve_right
  apply hprev
  rwa [Nat.sub_add_cancel (by omega)]

/-- Direct reuse of `Scheme4.neighbors_of_excluded_multiple` for excluded prime multiples. -/
theorem excluded_prime_multiple_neighbors {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j C : ℕ} (hq : q.Prime) (hM : A.max' hA.nonempty < (C + 1) * q)
    (hB : BThreshold C < q)
    (hmin : A.min' hA.nonempty < j * q) (hmax : j * q < A.max' hA.nonempty) :
    j * q - 1 ∈ A ∧ j * q + 1 ∈ A :=
  Scheme4.neighbors_of_excluded_multiple hA hq hM hB hmin hmax

/-- Corollary for a missing cofactor `j` of a prime row `q`. -/
theorem omitted_cofactor_neighbors_mem {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j : ℕ} (hmin : A.min' hA.nonempty < q * j) (hmax : q * j < A.max' hA.nonempty)
    (hmiss : q * j ∉ A) :
    q * j - 1 ∈ A ∧ q * j + 1 ∈ A :=
  missing_point_neighbors_mem hA hmin hmax hmiss

/-- Neighbor pair `{x - 1, x + 1}` of an integer `x`. -/
def siteNeighbors (x : ℕ) : Finset ℕ :=
  {x - 1, x + 1}

theorem siteNeighbors_card {x : ℕ} (hx : 1 ≤ x) : (siteNeighbors x).card = 2 := by
  have hne : x - 1 ≠ x + 1 := by omega
  simp [siteNeighbors, Finset.card_pair hne]

/-- Generalization of `Scheme20Row.disjoint_sparse_neighbor_pins` to any two
integers separated by at least `3`. -/
theorem siteNeighbors_disjoint {x y : ℕ} (hsep : x + 3 ≤ y) :
    Disjoint (siteNeighbors x) (siteNeighbors y) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [siteNeighbors, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  omega

/-- Exact pin count for any set `T` of integers `≥ 1` that are pairwise separated
by at least `3`. -/
theorem disjoint_siteNeighbors_card {T : Finset ℕ}
    (hpos : ∀ x ∈ T, 1 ≤ x)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x < y → x + 3 ≤ y) :
    (T.biUnion siteNeighbors).card = 2 * T.card := by
  have hpd : (T : Set ℕ).PairwiseDisjoint siteNeighbors := by
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact siteNeighbors_disjoint (hsep x hx y hy hlt)
    · exact (siteNeighbors_disjoint (hsep y hy x hx hgt)).symm
  rw [Finset.card_biUnion hpd]
  calc
    ∑ x ∈ T, (siteNeighbors x).card = ∑ _x ∈ T, 2 := by
      refine Finset.sum_congr rfl fun x hx => siteNeighbors_card (hpos x hx)
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Specialization to distinct omitted cofactors of a single integer `q ≥ 3`,
reusing `Scheme20Row.disjoint_sparse_neighbor_pins` directly. -/
theorem disjoint_cofactor_neighbor_pins_card {q : ℕ} {S : Finset ℕ}
    (hq : 3 ≤ q) (hpos : ∀ j ∈ S, 1 ≤ j) :
    (S.biUnion (neighborPins q)).card = 2 * S.card := by
  have hpd : (S : Set ℕ).PairwiseDisjoint (neighborPins q) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Scheme20Row.disjoint_sparse_neighbor_pins hq hlt
    · exact (Scheme20Row.disjoint_sparse_neighbor_pins hq hgt).symm
  rw [Finset.card_biUnion hpd]
  have hcard : ∀ j ∈ S, (neighborPins q j).card = 2 := by
    intro j hj
    have hj1 : 1 ≤ j := hpos j hj
    have hqj : 3 ≤ q * j := by nlinarith
    have hne : q * j - 1 ≠ q * j + 1 := by omega
    simp [neighborPins, Finset.card_pair hne]
  calc
    ∑ j ∈ S, (neighborPins q j).card = ∑ _j ∈ S, 2 := Finset.sum_congr rfl hcard
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every neighbor pin generated by interior omitted cofactors `T` belongs to `A`,
so `A` must contain at least `2 * T.card` distinct elements in `⋃_{j ∈ T} neighborPins q j`. -/
theorem omitted_interior_pins_subset {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q : ℕ} {T : Finset ℕ}
    (hbound : ∀ j ∈ T, A.min' hA.nonempty < q * j ∧ q * j < A.max' hA.nonempty)
    (hmiss : ∀ j ∈ T, q * j ∉ A) :
    T.biUnion (neighborPins q) ⊆ A := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hmin, hmax⟩ := hbound j hj
  obtain ⟨hm, hp⟩ := omitted_cofactor_neighbors_mem hA hmin hmax (hmiss j hj)
  simp only [neighborPins, Finset.mem_insert, Finset.mem_singleton] at hxj
  rcases hxj with rfl | rfl
  · exact hm
  · exact hp

/-- Two-prime adjacent-omission clash exclusion: two adjacent sites `q₁ * j₁` and
`q₂ * j₂` with `q₁ * j₁ + 1 = q₂ * j₂` strictly inside `(min A, max A)` cannot both
be omitted from `A`. -/
theorem no_adjacent_omissions_cross_prime {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q₁ j₁ q₂ j₂ : ℕ}
    (hmin : A.min' hA.nonempty ≤ q₁ * j₁)
    (hmax : q₁ * j₁ < A.max' hA.nonempty)
    (hadj : q₁ * j₁ + 1 = q₂ * j₂) :
    q₁ * j₁ ∈ A ∨ q₂ * j₂ ∈ A := by
  rw [← hadj]
  exact hA.gap_le_two (q₁ * j₁) hmin hmax

/-! ## 2. Multi-Hop Cascade Soundness & Two-Prime Resonance Identity -/

/-- A missing interior site `q * j ∉ A` whose neighbor `q * j + s` (`s ∈ {-1, 1}` via
`nb`) is divisible by `p` forces `nb / p` to be retained in `A`'s row for `p`. -/
theorem cascade_pin_from_omission {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j p nb : ℕ}
    (hmin : A.min' hA.nonempty < q * j) (hmax : q * j < A.max' hA.nonempty)
    (hmiss : q * j ∉ A)
    (hnb : nb = q * j - 1 ∨ nb = q * j + 1)
    (hdvd : p ∣ nb) :
    nb / p ∈ A.image (fun n => n / p) ∧ p * (nb / p) ∈ A := by
  obtain ⟨hm, hp_mem⟩ := omitted_cofactor_neighbors_mem hA hmin hmax hmiss
  have hmem : nb ∈ A := by
    rcases hnb with rfl | rfl
    · exact hm
    · exact hp_mem
  have hmul : p * (nb / p) = nb := Nat.mul_div_cancel' hdvd
  exact ⟨Finset.mem_image.mpr ⟨nb, hmem, rfl⟩, hmul.symm ▸ hmem⟩

/-- Hop-1 contradiction: omitting `q * j` forces a neighbor `nb` divisible by `p`,
contradicting an empty-row condition `∀ k, p * k ∉ A`. -/
theorem hop1_empty_row_contradiction {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j p nb : ℕ}
    (hmin : A.min' hA.nonempty < q * j) (hmax : q * j < A.max' hA.nonempty)
    (hmiss : q * j ∉ A)
    (hnb : nb = q * j - 1 ∨ nb = q * j + 1)
    (hdvd : p ∣ nb)
    (hempty : ∀ k : ℕ, p * k ∉ A) :
    False :=
  hempty (nb / p) (cascade_pin_from_omission hA hmin hmax hmiss hnb hdvd).2

/-- Hop-2 contradiction: if `A`'s row for `p` belongs to a family `opts` of valid
cofactor subsets and no `S ∈ opts` contains `k = nb / p`, then omitting `q * j` is impossible. -/
theorem hop2_forced_row_contradiction {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j p nb : ℕ} {opts : Finset (Finset ℕ)} {S_p : Finset ℕ}
    (hmin : A.min' hA.nonempty < q * j) (hmax : q * j < A.max' hA.nonempty)
    (hmiss : q * j ∉ A)
    (hnb : nb = q * j - 1 ∨ nb = q * j + 1)
    (hdvd : p ∣ nb)
    (hrow_mem : S_p ∈ opts)
    (hrow_spec : ∀ k : ℕ, p * k ∈ A → k ∈ S_p)
    (hinfeas : ∀ S ∈ opts, nb / p ∉ S) :
    False := by
  have hmem := (cascade_pin_from_omission hA hmin hmax hmiss hnb hdvd).2
  exact hinfeas S_p hrow_mem (hrow_spec (nb / p) hmem)

/-- Soundness of `forcedOut`: if every valid option `S ∈ opts` containing the pinned
cofactor `k` omits `k'`, then `p * k' ∉ A` whenever `p * k ∈ A`. -/
theorem forced_out_sound {A : Finset ℕ}
    {p k k' : ℕ} {opts : Finset (Finset ℕ)} {S_p : Finset ℕ}
    (hpin : p * k ∈ A)
    (hrow_mem : S_p ∈ opts)
    (hrow_in : ∀ x : ℕ, p * x ∈ A → x ∈ S_p)
    (hforced : ∀ S ∈ opts, k ∈ S → k' ∉ S) :
    p * k' ∉ A := by
  intro hbad
  exact hforced S_p hrow_mem (hrow_in k hpin) (hrow_in k' hbad)

/-- Hop-3 cascade contradiction: omitting `q * j` pins `nb₁ = p₁ * k₁ ∈ A`, which
forces `k₂` out of `S_{p₁}` (`p₁ * k₂ ∉ A`), whose neighbor `nb₂ = p₂ * k₂'` collides
with an infeasible row family `opts₂`. -/
theorem hop3_cascade_contradiction {A : Finset ℕ} (hA : IsExceptionalSet A)
    {q j p₁ nb₁ k₂ p₂ nb₂ : ℕ}
    {opts₁ opts₂ : Finset (Finset ℕ)} {S₁ S₂ : Finset ℕ}
    (hmin₁ : A.min' hA.nonempty < q * j) (hmax₁ : q * j < A.max' hA.nonempty)
    (hmiss₁ : q * j ∉ A)
    (hnb₁ : nb₁ = q * j - 1 ∨ nb₁ = q * j + 1) (hdvd₁ : p₁ ∣ nb₁)
    (hS₁_mem : S₁ ∈ opts₁)
    (hS₁_in : ∀ x : ℕ, p₁ * x ∈ A → x ∈ S₁)
    (hforced : ∀ S ∈ opts₁, nb₁ / p₁ ∈ S → k₂ ∉ S)
    (hmin₂ : A.min' hA.nonempty < p₁ * k₂) (hmax₂ : p₁ * k₂ < A.max' hA.nonempty)
    (hnb₂ : nb₂ = p₁ * k₂ - 1 ∨ nb₂ = p₁ * k₂ + 1) (hdvd₂ : p₂ ∣ nb₂)
    (hS₂_mem : S₂ ∈ opts₂)
    (hS₂_in : ∀ x : ℕ, p₂ * x ∈ A → x ∈ S₂)
    (hinfeas₂ : ∀ S ∈ opts₂, nb₂ / p₂ ∉ S) :
    False := by
  have hpin₁ : p₁ * (nb₁ / p₁) ∈ A :=
    (cascade_pin_from_omission hA hmin₁ hmax₁ hmiss₁ hnb₁ hdvd₁).2
  have hmiss₂ : p₁ * k₂ ∉ A :=
    forced_out_sound hpin₁ hS₁_mem hS₁_in hforced
  exact hop2_forced_row_contradiction hA hmin₂ hmax₂ hmiss₂ hnb₂ hdvd₂ hS₂_mem hS₂_in hinfeas₂

/-- Exact two-prime resonance hyperbola identity: with `Nᵢ = qᵢ * kᵢ` and `σ² = 1`,
`q₁ * j₁ - q₂ * j₂ = σ` is equivalent to
`(N₁ * j₁ - σ * k₁) * (N₂ * j₂ + σ * k₂) = N₁ * N₂ * j₁ * j₂`. -/
theorem two_prime_hyperbola_identity {N₁ N₂ j₁ j₂ q₁ q₂ k₁ k₂ σ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hσ : σ * σ = 1)
    (hN₁ : N₁ = q₁ * k₁) (hN₂ : N₂ = q₂ * k₂) :
    q₁ * j₁ - q₂ * j₂ = σ ↔
      (N₁ * j₁ - σ * k₁) * (N₂ * j₂ + σ * k₂) = N₁ * N₂ * j₁ * j₂ := by
  rw [hN₁, hN₂]
  have hfac :
      (q₁ * k₁ * j₁ - σ * k₁) * (q₂ * k₂ * j₂ + σ * k₂) - (q₁ * k₁) * (q₂ * k₂) * j₁ * j₂ =
        k₁ * k₂ * (σ * (q₁ * j₁ - q₂ * j₂) - σ * σ) := by ring
  constructor
  · intro h
    have hz : (q₁ * k₁ * j₁ - σ * k₁) * (q₂ * k₂ * j₂ + σ * k₂) -
        (q₁ * k₁) * (q₂ * k₂) * j₁ * j₂ = 0 := by
      rw [hfac, h, sub_self, mul_zero]
    linarith
  · intro h
    have hz : k₁ * k₂ * (σ * (q₁ * j₁ - q₂ * j₂) - σ * σ) = 0 := by
      rw [← hfac, h, sub_self]
    have hmul_ne : k₁ * k₂ ≠ 0 := mul_ne_zero hk₁ hk₂
    have hinner : σ * (q₁ * j₁ - q₂ * j₂) = σ * σ := by
      have := (mul_eq_zero.mp hz).resolve_left hmul_ne
      linarith
    have hσ_ne : σ ≠ 0 := by
      intro hz0
      rw [hz0, mul_zero] at hσ
      norm_num at hσ
    exact mul_left_cancel₀ hσ_ne hinner

/-! ## 3. Binomial Unordered-Subset Bound & Strict Improvement over `1/6` -/

/-- Exact cardinality of `Scheme19Row.smallWords B r` as a sum of binomial coefficients. -/
theorem small_words_card_eq_sum_choose (B r : ℕ) :
    (smallWords B r).card = ∑ t ∈ range (r + 1), B.choose t := by
  have hpart :
      smallWords B r = (range (r + 1)).biUnion (fun t => (Icc 1 B).powersetCard t) := by
    ext S
    simp only [smallWords, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩
      exact ⟨S.card, Nat.lt_succ_of_le hle, hsub, rfl⟩
    · rintro ⟨t, ht, hsub, hcard⟩
      exact ⟨hsub, by omega⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_powersetCard, Nat.card_Icc]
    simp
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have c₁ := (Finset.mem_powersetCard.mp hS₁).2
    have c₂ := (Finset.mem_powersetCard.mp hS₂).2
    exact hne (c₁.symm.trans c₂)

/-- Elementary binomial tail bound (no Stirling required):
for every `1 ≤ r ≤ B`, `∑_{t=0}^r C(B, t) ≤ (e * B / r)^r`. -/
theorem sum_choose_le_exp_mul_div_pow {B r : ℕ} (hr : 1 ≤ r) (hrB : r ≤ B) :
    (∑ t ∈ range (r + 1), (B.choose t : ℝ)) ≤ (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le hr hrB
  let p : ℝ := (r : ℝ) / (B : ℝ)
  have hp_pos : 0 < p := div_pos hr_pos hB_pos
  have hp_le1 : p ≤ 1 := (div_le_one hB_pos).mpr (by exact_mod_cast hrB)
  have h1 :
      p ^ r * (∑ t ∈ range (r + 1), (B.choose t : ℝ)) ≤
        ∑ t ∈ range (r + 1), (B.choose t : ℝ) * p ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htle : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hpow : p ^ r ≤ p ^ t := pow_le_pow_of_le_one hp_pos.le hp_le1 htle
    calc
      p ^ r * (B.choose t : ℝ) = (B.choose t : ℝ) * p ^ r := mul_comm _ _
      _ ≤ (B.choose t : ℝ) * p ^ t := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have h2 :
      ∑ t ∈ range (r + 1), (B.choose t : ℝ) * p ^ t ≤
        ∑ t ∈ range (B + 1), (B.choose t : ℝ) * p ^ t := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hrB)) (fun _ _ _ => by positivity)
  have h3 : ∑ t ∈ range (B + 1), (B.choose t : ℝ) * p ^ t = (1 + p) ^ B := by
    have := add_pow p 1 B
    rw [add_comm p 1] at this
    rw [this]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [mul_comm]
  have h4 : (1 + p) ^ B ≤ Real.exp (r : ℝ) := by
    have hle : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
    calc
      (1 + p) ^ B ≤ (Real.exp p) ^ B := pow_le_pow_left₀ (by linarith) hle B
      _ = Real.exp ((B : ℝ) * p) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (r : ℝ) := by
        congr 1
        dsimp [p]
        field_simp [hB_pos.ne']
  have hcomb : p ^ r * (∑ t ∈ range (r + 1), (B.choose t : ℝ)) ≤ Real.exp (r : ℝ) :=
    h1.trans (h2.trans (h3.le.trans h4))
  have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
  calc
    ∑ t ∈ range (r + 1), (B.choose t : ℝ)
        ≤ Real.exp (r : ℝ) / p ^ r := (le_div_iff₀' hpr_pos).mpr hcomb
    _ = (Real.exp 1) ^ r / p ^ r := by
        congr 1
        rw [← Real.exp_nat_mul, mul_one]
    _ = (Real.exp 1 / p) ^ r := by rw [← div_pow]
    _ = (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r := by
        congr 1
        dsimp [p]
        field_simp [hr_pos.ne', hB_pos.ne']

/-- Sharper unconditional exception count replacing `(B + 1)^r` with `(e * B / r)^r`. -/
theorem co_exception_count_binom {M B r : ℕ} (m : 0 < M) (hr : 1 ≤ r) (hrB : r ≤ B) :
    ((coExceptions M B r).card : ℝ) * Real.log M ≤
      12 * (B : ℝ) ^ 3 * (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r := by
  let I := Icc 1 B
  have e : I.card = B := by simp [I, Nat.card_Icc]
  have h (l : ℕ) (hl : l ∈ I) (b : ℕ) (hb : b ∈ I) (T : Finset ℕ) :
      ((dualFactors M l b T).card : ℝ) * Real.log M ≤ 12 * B := by
    have sub : Icc l b ⊆ Icc 1 b := Icc_subset_Icc (mem_Icc.mp hl).1 le_rfl
    have p := Real.log_nonneg (show 1 ≤ (M : ℝ) by exact_mod_cast m)
    unfold dualFactors
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) p)
    rw [Nat.cast_add, add_mul]
    apply (add_le_add (row_prime_count m ((inter_subset_left (s₂ := T)).trans sub))
      (row_prime_count m ((sdiff_subset (t := T)).trans sub))).trans
    linarith [show (b : ℝ) ≤ B by exact_mod_cast (mem_Icc.mp hb).2]
  have hstep :
      ((coExceptions M B r).card : ℝ) * Real.log M ≤
        (I.card : ℝ) * (I.card * ((smallWords B r).card * (12 * (B : ℝ)))) :=
    co_union_estimate m I _ (fun l hl => co_union_estimate m I _ fun b hb =>
      co_union_estimate m (smallWords B r) _ fun T _ => h l hl b hb T)
  have hwords : ((smallWords B r).card : ℝ) ≤ (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r := by
    rw [small_words_card_eq_sum_choose, Nat.cast_sum]
    exact sum_choose_le_exp_mul_div_pow hr hrB
  rw [e] at hstep
  calc
    ((coExceptions M B r).card : ℝ) * Real.log M
        ≤ (B : ℝ) * ((B : ℝ) * ((smallWords B r).card * (12 * (B : ℝ)))) := hstep
    _ = 12 * (B : ℝ) ^ 3 * ((smallWords B r).card : ℝ) := by ring
    _ ≤ 12 * (B : ℝ) ^ 3 * (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left hwords (by positivity)

/-- Monotonicity helper (elementary, no derivatives):
`r ↦ r * log (e * C / r)` is nondecreasing on `(0, C]`. -/
theorem mul_log_exp_div_mono {C r R : ℝ} (hC : 0 < C) (hr : 0 < r) (hrR : r ≤ R) (hRC : R ≤ C) :
    r * Real.log (Real.exp 1 * C / r) ≤ R * Real.log (Real.exp 1 * C / R) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hrR
  have hlog_Rr : r * Real.log (R / r) ≤ R - r := by
    have h := Real.log_le_sub_one_of_pos (div_pos hR_pos hr)
    have hmul := mul_le_mul_of_nonneg_left h hr.le
    have hcancel : r * (R / r - 1) = R - r := by field_simp [hr.ne']
    linarith
  have hdiff :
      R * Real.log (Real.exp 1 * C / R) - r * Real.log (Real.exp 1 * C / r) =
        (R - r) * Real.log (Real.exp 1 * C / R) - r * Real.log (R / r) := by
    rw [Real.log_div (by positivity) hR_pos.ne',
        Real.log_div (by positivity) hr.ne',
        Real.log_div hR_pos.ne' hr.ne']
    ring
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * C / R) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 * C / R := by
      rw [le_div_iff₀ hR_pos]
      exact mul_le_mul_of_nonneg_left hRC (Real.exp_pos 1).le
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * C / R) := Real.log_le_log (Real.exp_pos 1) h1
  have hprod : R - r ≤ (R - r) * Real.log (Real.exp 1 * C / R) := by
    nlinarith
  linarith

/-- Unconditional strict exponent improvement over `Scheme19Row.co_exception_power`:
for EVERY real `A ≥ 1` and `ε > 0`, eventually in `M`,
`|(outsideRows A M)| ≤ M ^ ((A - 1) / (6 * A) + ε)`.
Since `(A - 1) / (6 * A) = 1/6 - 1/(6 * A) < 1/6`, this strictly improves Scheme 19's
`1/6 + ε` bound for every fixed `A ≥ 1` (and yields `M ^ ε` at `A = 1`). -/
theorem cosparse_binom_exponent {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      ((outsideRows A M).card : ℝ) ≤ (M : ℝ) ^ ((A - 1) / (6 * A) + ε) := by
  have hAp : 0 < A := by linarith
  have ht : Tendsto (fun M : ℕ => Real.log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun M : ℕ => Real.log (Real.log M)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [
    eventually_gt_atTop 1,
    ht.eventually (eventually_ge_atTop (12 * A)),
    hv.eventually (eventually_ge_atTop 12),
    hv.eventually (eventually_ge_atTop (4 / ε)),
    hv.eventually (isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < ε)),
    ht.eventually (isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < 1 / (6 * A))),
    ht.eventually (isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < ε / (8 * A)))
  ] with M hM hx_big hlx_12 hlx_inv hllx_s hlx_6A hlx_eps
  change 12 * A ≤ Real.log M at hx_big
  change 12 ≤ Real.log (Real.log M) at hlx_12
  change 4 / ε ≤ Real.log (Real.log M) at hlx_inv
  set x : ℝ := Real.log M
  set lx : ℝ := Real.log x
  set llx : ℝ := Real.log lx
  have hx_pos : 0 < x := by linarith
  have hlx_pos : 0 < lx := by linarith
  have hllx_pos : 0 < llx := Real.log_pos (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hx_pos, abs_of_pos hlx_pos,
    abs_of_pos hllx_pos] at hllx_s hlx_6A hlx_eps
  set B : ℕ := coLimit A M
  set r : ℕ := coRadius A M
  have hr_ge1 : 1 ≤ r := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    have : lx ≤ x / (6 * A) := by
      have := hlx_6A
      rw [div_mul_eq_mul_div, one_mul] at this
      exact this
    exact (one_le_div (by positivity : 0 < 6 * A * lx)).mpr
      (by linarith [(le_div_iff₀ (by positivity : 0 < 6 * A)).mp this])
  have hB_le : (B : ℝ) ≤ x ^ A := Nat.floor_le (by positivity)
  have hr_le : (r : ℝ) ≤ x / (6 * A * lx) := Nat.floor_le (by positivity)
  have hr_le_B : r ≤ B := by
    have hr_lt_x : (r : ℝ) ≤ x := by
      have hd : 1 ≤ 6 * A * lx := by nlinarith
      exact hr_le.trans (div_le_self hx_pos.le hd)
    have hx_le_xA : x ≤ x ^ A := by
      have hx1 : 1 ≤ x := by linarith
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hA
    exact Nat.le_floor (hr_lt_x.trans hx_le_xA)
  have hcount : ((outsideRows A M).card : ℝ) * x ≤
      12 * (B : ℝ) ^ 3 * (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r :=
    co_exception_count_binom (by omega : 0 < M) hr_ge1 hr_le_B
  have hcard_le : ((outsideRows A M).card : ℝ) ≤
      12 * (B : ℝ) ^ 3 * (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ x)).trans hcount
  -- Bound B^r / r^r ≤ (e * x^A / R)^R where R = x / (6 * A * lx)
  set R : ℝ := x / (6 * A * lx)
  have hR_pos : 0 < R := by positivity
  have hR_le_xA : R ≤ x ^ A := by
    have hx1 : 1 ≤ x := by linarith
    have hd : 1 ≤ 6 * A * lx := by nlinarith
    exact (div_le_self hx_pos.le hd).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 hA)
  have hr_pos_R : (0 : ℝ) < r := by exact_mod_cast hr_ge1
  have hB_pos : 0 < (B : ℝ) := by exact_mod_cast lt_of_lt_of_le hr_ge1 hr_le_B
  have hpow_bound :
      (r : ℝ) * Real.log (Real.exp 1 * (B : ℝ) / (r : ℝ)) ≤
        R * Real.log (Real.exp 1 * x ^ A / R) := by
    have hstep1 :
        Real.log (Real.exp 1 * (B : ℝ) / (r : ℝ)) ≤
          Real.log (Real.exp 1 * x ^ A / (r : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB_le (Real.exp_pos 1).le) hr_pos_R.le
    exact (mul_le_mul_of_nonneg_left hstep1 hr_pos_R.le).trans
      (mul_log_exp_div_mono (by positivity) hr_pos_R hr_le hR_le_xA)
  have hlog_ratio :
      R * Real.log (Real.exp 1 * x ^ A / R) ≤
        ((A - 1) / (6 * A) + ε / 2) * x := by
    have harg : Real.exp 1 * x ^ A / R =
        (6 * A * Real.exp 1) * x ^ (A - 1) * lx := by
      dsimp [R]
      rw [Real.rpow_sub hx_pos, Real.rpow_one]
      field_simp [hx_pos.ne', hAp.ne', hlx_pos.ne']
    rw [harg, Real.log_mul (by positivity) hlx_pos.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hx_pos]
    have hlog_c : Real.log (6 * A * Real.exp 1) = Real.log 6 + Real.log A + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
          Real.log_mul (by norm_num) hAp.ne', Real.log_exp]
    have hbound_c : Real.log (6 * A * Real.exp 1) ≤ 6 * A := by
      rw [hlog_c]
      have h6 : Real.log (6 : ℝ) ≤ 5 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hAl : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos hAp
      linarith
    have hR_main : R * ((A - 1) * lx) = ((A - 1) / (6 * A)) * x := by
      dsimp [R]
      field_simp [hAp.ne', hlx_pos.ne']
    have hR_rem : R * (Real.log (6 * A * Real.exp 1) + llx) ≤ (ε / 2) * x := by
      have hstep : R * (Real.log (6 * A * Real.exp 1) + llx) ≤
          R * (6 * A + ε * lx) :=
        mul_le_mul_of_nonneg_left (by linarith) hR_pos.le
      calc
        R * (Real.log (6 * A * Real.exp 1) + llx)
            ≤ R * (6 * A + ε * lx) := hstep
        _ = x / lx + ε / (6 * A) * x := by
            dsimp [R]; field_simp [hAp.ne', hlx_pos.ne']
        _ ≤ (ε / 4) * x + (ε / 6) * x := by
            have h1 : x / lx ≤ (ε / 4) * x := by
              rw [div_le_iff₀ hlx_pos]
              have h4 : 4 ≤ ε * lx := (div_le_iff₀' hε).mp hlx_inv
              nlinarith
            have h2 : ε / (6 * A) ≤ ε / 6 :=
              div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
            linarith [mul_le_mul_of_nonneg_right h2 hx_pos.le]
        _ ≤ (ε / 2) * x := by nlinarith
    linarith
  have h12B3 : Real.log (12 * (B : ℝ) ^ 3) ≤ (ε / 2) * x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlogB : Real.log (B : ℝ) ≤ A * lx := by
      calc Real.log (B : ℝ) ≤ Real.log (x ^ A) := Real.log_le_log hB_pos hB_le
        _ = A * lx := Real.log_rpow hx_pos A
    have hlog12 : Real.log (12 : ℝ) ≤ 12 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have hA_lx : 8 * A * lx ≤ ε * x := by
      rw [div_mul_eq_mul_div] at hlx_eps
      linarith [(le_div_iff₀ (by positivity : 0 < 8 * A)).mp hlx_eps]
    have h12_bd : (12 : ℝ) ≤ A * lx := by nlinarith
    push_cast
    linarith
  rw [Real.rpow_def_of_pos (by positivity : 0 < (M : ℝ)), mul_comm x]
  refine hcard_le.trans ?_
  have hlhs_pos : 0 < 12 * (B : ℝ) ^ 3 * (Real.exp 1 * (B : ℝ) / (r : ℝ)) ^ r := by
    have hB_pos : 0 < (B : ℝ) := by exact_mod_cast lt_of_lt_of_le hr_ge1 hr_le_B
    positivity
  rw [← Real.log_le_log_iff hlhs_pos (Real.exp_pos _), Real.log_exp,
      Real.log_mul (by
        have hB_pos : 0 < (B : ℝ) := by exact_mod_cast lt_of_lt_of_le hr_ge1 hr_le_B
        positivity) (by
        have hB_pos : 0 < (B : ℝ) := by exact_mod_cast lt_of_lt_of_le hr_ge1 hr_le_B
        positivity),
      Real.log_pow]
  linarith

/-! ## 4. Fixed-`K` Cascade Cancellation Inequality (Barrier) -/

/-- Exact asymptotic cancellation between the cosparse radius
`x / (6 * A * log x)` and any polylogarithmic forbidden-prime pin density
`2 * K * log x / x`: the product is identically the constant `K / (3 * A)`. -/
theorem cascade_cancellation_const {A K x : ℝ} (hA : A ≠ 0) (hx : 0 < x)
    (hlx : Real.log x ≠ 0) :
    (x / (6 * A * Real.log x)) * (2 * K * Real.log x / x) = K / (3 * A) := by
  field_simp [hA, hx.ne', hlx]
  ring

/-- Exponential survival bound `(1 - δ) ^ r ≤ exp (-r * δ)` for `0 ≤ δ ≤ 1`. -/
theorem survival_prob_le_exp {δ : ℝ} (hδ1 : δ ≤ 1) (r : ℕ) :
    (1 - δ) ^ r ≤ Real.exp (-(r : ℝ) * δ) := by
  have h0 : 0 ≤ 1 - δ := by linarith
  have hstep : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  calc
    (1 - δ) ^ r ≤ (Real.exp (-δ)) ^ r := pow_le_pow_left₀ h0 hstep r
    _ = Real.exp ((r : ℝ) * (-δ)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(r : ℝ) * δ) := by ring_nf

/-- Combined fixed-`K` cascade barrier: when `r = x / (6 * A * log x)` and
`δ = 2 * K * log x / x ≤ 1`, the survival factor satisfies
`(1 - δ) ^ r ≤ exp (-K / (3 * A))` (constant factor, independent of `M`). -/
theorem cascade_fixed_K_survival {A K x : ℝ} {r : ℕ}
    (hA : 0 < A) (hx : 0 < x) (hlx : 0 < Real.log x)
    (hδ1 : 2 * K * Real.log x / x ≤ 1)
    (hr : (r : ℝ) = x / (6 * A * Real.log x)) :
    (1 - 2 * K * Real.log x / x) ^ r ≤ Real.exp (-(K / (3 * A))) := by
  have h := survival_prob_le_exp hδ1 r
  rw [hr] at h
  have heq : -(x / (6 * A * Real.log x)) * (2 * K * Real.log x / x) = -(K / (3 * A)) := by
    have := cascade_cancellation_const (K := K) hA.ne' hx hlx.ne'
    linarith
  rwa [heq] at h

end

end Erdos287.Scheme20Cascade
