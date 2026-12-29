import Erdos287.Scheme21PowerBand

/-!
# Scheme 22: Global Carry Towers, Forced Prime-Power Omissions & Non-Mass Rigidity

Round 5 (Direction R5-B) formalization for Erdős Problem #287 (`Project522`).

This module moves beyond pure mass-budget arguments on `(M^θ, M^φ]` by formalizing:

1. **Unique top prime-power forced omissions** (`unique_top_prime_power_omitted`,
   `unique_top_prime_power_in_Ioc`, `forced_omission_pins_neighbors`,
   `unique_top_prime_power_pins_neighbors`, `two_pow_unique_in_third_interval`,
   `two_pow_forced_omission`, `empty_top_layer_forced_omission`,
   `two_element_top_layer_forced_omission`).
2. **General `v_p` and `v_2` top-layer cascades** (`vp_cascade_step`,
   `vp_cascade_unique_omitted`, `v2_layer_sum_eq_card`, `v2_cascade_card_even`,
   `v2_second_top_layer_unique`, `v2_top_two_layers_empty`,
   `v2_third_top_layer_empty_low`).
3. **Non-mass rigidity via forced-omission self-collisions**
   (`adjacent_forced_omission_contradiction`, `endpoint_forced_omission_contradiction`,
   `union_forced_omission_contradiction`, `empty_row_multiple_forced_omitted`,
   `p_sq_minus_one_not_div_by_large_prime`, `large_prime_not_dvd_top_pp`,
   `prime_power_layers_disjoint`, `top_layers_pairwise_disjoint`).
4. **Near-parity repair feasibility and mass bounds**
   (`v2_single_omission_hits_any_target`, `even_single_omission_of_consecutive_ge_2p`,
   `near_parity_no_adjacent_omissions`, `near_parity_repair_mass_le`,
   `small_prime_repair_mass_le`).

All theorems use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) and no external assumptions.
-/

namespace Erdos287.Scheme22GlobalCarry

open Finset Real Scheme4 Scheme14 Scheme17Hyper Scheme18Global Scheme19Row Scheme21PowerBand
open scoped Classical
noncomputable section

set_option maxHeartbeats 900000

variable {A : Finset ℕ} {L M p q r s t k e : ℕ}

/-! ## Part 1: Unique Top Prime-Power Forced Omissions -/

/-- If `M < p^(e+1)` (`e ≥ 1`), `mass A = 1`, and `k₀` is the unique cofactor in
`vpLayer A p e`, then `k₀ * p^e ∉ A` (since a singleton reciprocal cannot be `0` in `ZMod p`). -/
theorem unique_top_prime_power_omitted (hp : p.Prime) (he : 1 ≤ e)
    (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M) (hsmall : M < p ^ (e + 1)) (one : mass A = 1)
    {k₀ : ℕ} (huniq : ∀ j, j ∈ vpLayer A p e → j = k₀) :
    k₀ * p ^ e ∉ A := by
  intro hmem
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < k₀ * p ^ e := (inside _ hmem).1
  have hk₀_ndvd : ¬ p ∣ k₀ := by
    intro hd
    have hdvd : p ^ (e + 1) ∣ k₀ * p ^ e := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_right hd (p ^ e)
    exact hsmall.not_ge ((Nat.le_of_dvd hpos hdvd).trans (inside _ hmem).2)
  have hk₀_in : k₀ ∈ vpLayer A p e :=
    mem_filter.mpr ⟨(mem_cofactorSet (pow_pos hp.pos e)).mpr hmem, hk₀_ndvd⟩
  have hlayer_eq : vpLayer A p e = {k₀} := by
    ext j
    simp only [mem_singleton]
    exact ⟨huniq j, fun hj => hj.symm ▸ hk₀_in⟩
  have hzero := vpLayer_top_zero_mod_p hp inside he hsmall one
  rw [hlayer_eq, sum_singleton] at hzero
  have hk₀_nz : (k₀ : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k₀ p).mp hk₀_ndvd
  exact inv_ne_zero hk₀_nz hzero

/-- Interval form: if `m` is the unique multiple of `p^e` in `Ioc L M` with `M < p^(e+1)`,
then any `A ⊆ Ioc L M` with `mass A = 1` must omit `m`. -/
theorem unique_top_prime_power_in_Ioc (hp : p.Prime) (he : 1 ≤ e)
    (hsub : A ⊆ Ioc L M) (one : mass A = 1) (hsmall : M < p ^ (e + 1))
    {m : ℕ} (_hm_mem : m ∈ Ioc L M) (hm_dvd : p ^ e ∣ m)
    (huniq : ∀ n ∈ Ioc L M, p ^ e ∣ n → n = m) :
    m ∉ A := by
  have inside : ∀ n ∈ A, 0 < n ∧ n ≤ M := fun n hn => by
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (hsub hn)
    exact ⟨lt_of_le_of_lt (Nat.zero_le L) hl, hr⟩
  have hm_eq : (m / p ^ e) * p ^ e = m := Nat.div_mul_cancel hm_dvd
  have h := unique_top_prime_power_omitted hp he inside hsmall one (k₀ := m / p ^ e) ?_
  · rwa [hm_eq] at h
  · intro j hj
    have hjm : j * p ^ e ∈ A := (mem_cofactorSet (pow_pos hp.pos e)).mp (mem_filter.mp hj).1
    have heq : j * p ^ e = m := huniq _ (hsub hjm) (dvd_mul_left _ _)
    rw [← hm_eq] at heq
    exact Nat.mul_right_cancel (pow_pos hp.pos e) heq

/-- Any gap-≤2 set `A` omitting `m` must retain both `m - 1` and `m + 1` whenever
they lie inside `Ioc L M`. -/
theorem forced_omission_pins_neighbors
    (hgap : ∀ n ∈ Ioc L M, n + 1 ∈ Ioc L M → n ∈ A ∨ n + 1 ∈ A)
    {m : ℕ} (hm_not : m ∉ A) (hm_mem : m ∈ Ioc L M) :
    (m - 1 ∈ Ioc L M → 1 ≤ m → m - 1 ∈ A) ∧ (m + 1 ∈ Ioc L M → m + 1 ∈ A) := by
  constructor
  · intro hprev hm1
    have heq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    exact (hgap (m - 1) hprev (heq.symm ▸ hm_mem)).resolve_right (heq.symm ▸ hm_not)
  · intro hnext
    exact (hgap m hm_mem hnext).resolve_left hm_not

/-- Combined theorem: a unique top prime-power multiple `m` in `Ioc L M` satisfies
`m ∉ A`, and if `m - 1, m + 1 ∈ Ioc L M`, both neighbors belong to `A`. -/
theorem unique_top_prime_power_pins_neighbors (hp : p.Prime) (he : 1 ≤ e)
    (hsub : A ⊆ Ioc L M) (one : mass A = 1)
    (hgap : ∀ n ∈ Ioc L M, n + 1 ∈ Ioc L M → n ∈ A ∨ n + 1 ∈ A)
    (hsmall : M < p ^ (e + 1)) {m : ℕ} (hm_mem : m ∈ Ioc L M) (hm_dvd : p ^ e ∣ m)
    (huniq : ∀ n ∈ Ioc L M, p ^ e ∣ n → n = m) :
    m ∉ A ∧ (m - 1 ∈ Ioc L M → 1 ≤ m → m - 1 ∈ A) ∧ (m + 1 ∈ Ioc L M → m + 1 ∈ A) := by
  have hm_not := unique_top_prime_power_in_Ioc hp he hsub one hsmall hm_mem hm_dvd huniq
  exact ⟨hm_not, forced_omission_pins_neighbors hgap hm_not hm_mem⟩

/-- For `L = M / 3` and `2^k ≤ M < 2^(k+1)` (`k ≥ 1`), `2^k` is the unique multiple of
`2^k` inside `Ioc (M / 3) M`. -/
theorem two_pow_unique_in_third_interval (_hk : 1 ≤ k)
    (hlo : 2 ^ k ≤ M) (hhi : M < 2 ^ (k + 1)) :
    2 ^ k ∈ Ioc (M / 3) M ∧ ∀ n ∈ Ioc (M / 3) M, 2 ^ k ∣ n → n = 2 ^ k := by
  have hpow_pos : 0 < 2 ^ k := pow_pos (by decide) k
  have hdiv : M / 3 < 2 ^ k := by
    have : M < 3 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    omega
  refine ⟨mem_Ioc.mpr ⟨hdiv, hlo⟩, ?_⟩
  intro n hn hdvd
  obtain ⟨hnl, hnh⟩ := mem_Ioc.mp hn
  obtain ⟨j, rfl⟩ := hdvd
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    simp [this] at hnl
  have hj_lt2 : j < 2 := by
    by_contra hge
    have h2 : 2 ≤ j := by omega
    have : 2 ^ (k + 1) ≤ 2 ^ k * j := by
      rw [pow_succ']
      calc
        2 * 2 ^ k = 2 ^ k * 2 := mul_comm _ _
        _ ≤ 2 ^ k * j := Nat.mul_le_mul_left _ h2
    omega
  have hj1 : j = 1 := by omega
  simp [hj1]

/-- Special case `p = 2`: for any `A ⊆ Ioc (M / 3) M` with `mass A = 1` and
`2^k ≤ M < 2^(k+1)` (`k ≥ 1`), `2^k ∉ A`, and if `A` has gaps `≤ 2` and
`2^k - 1, 2^k + 1 ∈ Ioc (M / 3) M`, then both `2^k - 1 ∈ A` and `2^k + 1 ∈ A`. -/
theorem two_pow_forced_omission (hk : 1 ≤ k) (hlo : 2 ^ k ≤ M) (hhi : M < 2 ^ (k + 1))
    (hsub : A ⊆ Ioc (M / 3) M) (one : mass A = 1)
    (hgap : ∀ n ∈ Ioc (M / 3) M, n + 1 ∈ Ioc (M / 3) M → n ∈ A ∨ n + 1 ∈ A) :
    2 ^ k ∉ A ∧
    (2 ^ k - 1 ∈ Ioc (M / 3) M → 2 ^ k - 1 ∈ A) ∧
    (2 ^ k + 1 ∈ Ioc (M / 3) M → 2 ^ k + 1 ∈ A) := by
  obtain ⟨hm_mem, huniq⟩ := two_pow_unique_in_third_interval hk hlo hhi
  have h1 := unique_top_prime_power_pins_neighbors Nat.prime_two hk hsub one hgap hhi
    hm_mem (dvd_refl _) huniq
  have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  exact ⟨h1.1, fun hp => h1.2.1 hp hge1, h1.2.2⟩

/-- General empty-top-layer forced omission: if no nonempty subset of the cofactor pool
`J = (Icc (L / p^e + 1) (M / p^e)).filter (¬ p ∣ ·)` has reciprocal sum `0` in `ZMod p`,
then `vpLayer A p e = ∅` and every multiple of `p^e` in `Ioc L M` is omitted from `A`. -/
theorem empty_top_layer_forced_omission (hp : p.Prime) (he : 1 ≤ e)
    (hsub : A ⊆ Ioc L M) (one : mass A = 1) (hsmall : M < p ^ (e + 1))
    (hempty : ∀ S ⊆ (Icc (L / p ^ e + 1) (M / p ^ e)).filter (fun j => ¬ p ∣ j),
      S.Nonempty → (∑ j ∈ S, (j : ZMod p)⁻¹) ≠ 0) :
    vpLayer A p e = ∅ ∧ ∀ n ∈ Ioc L M, p ^ e ∣ n → n ∉ A := by
  have inside : ∀ n ∈ A, 0 < n ∧ n ≤ M := fun n hn => by
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (hsub hn)
    exact ⟨lt_of_le_of_lt (Nat.zero_le L) hl, hr⟩
  have hL_sub : vpLayer A p e ⊆ (Icc (L / p ^ e + 1) (M / p ^ e)).filter (fun j => ¬ p ∣ j) := by
    intro j hj
    obtain ⟨hj_cof, hj_ndvd⟩ := mem_filter.mp hj
    have hmem := (mem_cofactorSet (pow_pos hp.pos e)).mp hj_cof
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (hsub hmem)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hj_ndvd⟩
    · have hlt : L / p ^ e < j := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)]
        linarith [mul_comm j (p ^ e)]
      omega
    · rw [Nat.le_div_iff_mul_le (pow_pos hp.pos e)]
      exact hr
  have hzero := vpLayer_top_zero_mod_p hp inside he hsmall one
  have hLe : vpLayer A p e = ∅ := by
    by_contra hne
    exact hempty _ hL_sub (nonempty_iff_ne_empty.mpr hne) hzero
  refine ⟨hLe, fun n hn hdvd hmem => ?_⟩
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hn).1
  have hk_ndvd : ¬ p ∣ (n / p ^ e) := by
    intro hd
    have hdv : p ^ (e + 1) ∣ n := by
      rw [pow_succ', ← Nat.div_mul_cancel hdvd]
      exact Nat.mul_dvd_mul_right hd (p ^ e)
    exact hsmall.not_ge ((Nat.le_of_dvd hpos hdv).trans (mem_Ioc.mp hn).2)
  have hkin : n / p ^ e ∈ vpLayer A p e :=
    mem_filter.mpr ⟨(mem_cofactorSet (pow_pos hp.pos e)).mpr
      (by rwa [Nat.div_mul_cancel hdvd]), hk_ndvd⟩
  rw [hLe] at hkin
  simp at hkin

/-- Clean two-element corollary for `p ≥ 5`: if `M < 3 * p^e` and `p^e ≤ M < p^(e+1)`
(for example, `p ∈ (√(M/3), √M]` with `e = 2`), then NO nonempty subset of `{1, 2}` sums
to `0` in `ZMod p`, so both `p^e` and `2 * p^e` (if in `Ioc L M`) are forced omitted. -/
theorem two_element_top_layer_forced_omission (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hsub : A ⊆ Ioc L M) (one : mass A = 1) (hsmall : M < p ^ (e + 1))
    (hhi : M < 3 * p ^ e) :
    ∀ n ∈ Ioc L M, p ^ e ∣ n → n ∉ A := by
  have : Fact p.Prime := ⟨hp⟩
  have hM_div : M / p ^ e ≤ 2 := by
    have hpos : 0 < p ^ e := pow_pos hp.pos e
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hhi)
  have hsub_12 : (Icc (L / p ^ e + 1) (M / p ^ e)).filter (fun j => ¬ p ∣ j) ⊆ {1, 2} := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have hj_ge1 : 1 ≤ j := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1)
    have hj_le2 : j ≤ 2 := h2.trans hM_div
    simp only [mem_insert, mem_singleton]
    omega
  have hno_zero : ∀ S ⊆ (Icc (L / p ^ e + 1) (M / p ^ e)).filter (fun j => ¬ p ∣ j),
      S.Nonempty → (∑ j ∈ S, (j : ZMod p)⁻¹) ≠ 0 := by
    intro S hS hne
    have hS12 : S ⊆ {1, 2} := hS.trans hsub_12
    have h2nz : (2 : ZMod p) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
    have h3nz : (3 : ZMod p) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h); omega
    have hcases : S = {1} ∨ S = {2} ∨ S = {1, 2} := by
      have h1 : 1 ∈ S ∨ 1 ∉ S := em _
      have h2 : 2 ∈ S ∨ 2 ∉ S := em _
      rcases h1 with ha | ha <;> rcases h2 with hb | hb
      · right; right; ext x; constructor
        · intro hx; exact hS12 hx
        · intro hx; rcases mem_insert.mp hx with rfl | hx2
          · exact ha
          · exact (mem_singleton.mp hx2) ▸ hb
      · left; ext x; constructor
        · intro hx; have := hS12 hx
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hb
        · intro hx; exact (mem_singleton.mp hx) ▸ ha
      · right; left; ext x; constructor
        · intro hx; have := hS12 hx
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · exact absurd hx ha
          · rfl
        · intro hx; exact (mem_singleton.mp hx) ▸ hb
      · exfalso
        obtain ⟨x, hx⟩ := hne
        have := hS12 hx
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact ha hx
        · exact hb hx
    rcases hcases with rfl | rfl | rfl
    · simp
    · simp [h2nz]
    · rw [sum_pair (by decide : (1 : ℕ) ≠ 2)]
      push_cast
      intro hzero
      have hmul : (2 : ZMod p) * ((1 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) = 0 := by
        rw [hzero, mul_zero]
      have h3eq : (2 : ZMod p) * ((1 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) = 3 := by
        rw [inv_one, mul_add, mul_one, mul_inv_cancel₀ h2nz]
        norm_num
      exact h3nz (h3eq.symm.trans hmul)
  exact (empty_top_layer_forced_omission hp he hsub one hsmall hno_zero).2

/-! ## Part 2: General `v_p` and `v_2` Top-Layer Cascades -/

/-- General `v_p` cascade step: if all higher layers `s < t ≤ r` are empty, then the carry
from above vanishes, so `vpLayer A p s` itself has reciprocal sum `0` in `ZMod p`. -/
theorem vp_cascade_step (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (hsmall : M < p ^ (r + 1)) (one : mass A = 1) (hs1 : 1 ≤ s) (hsr : s < r)
    (habove : ∀ t ∈ Icc (s + 1) r, vpLayer A p t = ∅) :
    (∑ j ∈ vpLayer A p s, (j : ZMod p)⁻¹) = 0 := by
  have h := (vpLayer_layer_congruence hp inside hsmall one hs1 hsr).2
  have htail_zero :
      (∑ t ∈ Icc (s + 1) r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) /
        (p : ℚ) ^ (r - s) = 0 := by
    have hsum0 : (∑ t ∈ Icc (s + 1) r, (p : ℚ) ^ (r - t) * mass (vpLayer A p t)) = 0 :=
      sum_eq_zero fun t ht => by simp [habove t ht, mass]
    simp [hsum0]
  rw [htail_zero] at h
  have hres0 : residue p 0 = 0 := by simp [residue]
  rw [hres0, neg_zero] at h
  exact h

/-- Cascading unique omission: if all higher layers `s < t ≤ r` are empty and `m = k₀ * p^s`
is the unique `p`-primitive multiple of `p^s` in `Ioc L M`, then `m ∉ A` and
`vpLayer A p s = ∅` (propagating the cascade one step further down). -/
theorem vp_cascade_unique_omitted (hp : p.Prime) (hsub : A ⊆ Ioc L M)
    (hsmall : M < p ^ (r + 1)) (one : mass A = 1) (hs1 : 1 ≤ s) (hsr : s < r)
    (habove : ∀ t ∈ Icc (s + 1) r, vpLayer A p t = ∅)
    {k₀ : ℕ} (huniq : ∀ n ∈ Ioc L M, p ^ s ∣ n → ¬ p ^ (s + 1) ∣ n → n = k₀ * p ^ s) :
    vpLayer A p s = ∅ ∧ k₀ * p ^ s ∉ A := by
  have : Fact p.Prime := ⟨hp⟩
  have inside : ∀ n ∈ A, 0 < n ∧ n ≤ M := fun n hn => by
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (hsub hn)
    exact ⟨lt_of_le_of_lt (Nat.zero_le L) hl, hr⟩
  have hzero := vp_cascade_step hp inside hsmall one hs1 hsr habove
  have hsub_sing : vpLayer A p s ⊆ {k₀} := by
    intro j hj
    obtain ⟨hj_cof, hj_ndvd⟩ := mem_filter.mp hj
    have hmem := (mem_cofactorSet (pow_pos hp.pos s)).mp hj_cof
    have hnsucc : ¬ p ^ (s + 1) ∣ j * p ^ s := by
      intro hd
      rw [pow_succ'] at hd
      exact hj_ndvd ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos s)).mp hd)
    have heq := huniq _ (hsub hmem) (dvd_mul_left _ _) hnsucc
    exact mem_singleton.mpr (Nat.mul_right_cancel (pow_pos hp.pos s) heq)
  have hempty : vpLayer A p s = ∅ := by
    by_contra hne
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hne
    have hjeq : j = k₀ := mem_singleton.mp (hsub_sing hj)
    have hEq : vpLayer A p s = {k₀} := by
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx => mem_singleton.mp (hsub_sing hx), fun hx => hx.symm ▸ (hjeq ▸ hj)⟩
    rw [hEq, sum_singleton] at hzero
    have hk₀_ndvd : ¬ p ∣ k₀ := hjeq ▸ (mem_filter.mp hj).2
    exact inv_ne_zero (mt (ZMod.natCast_eq_zero_iff k₀ p).mp hk₀_ndvd) hzero
  refine ⟨hempty, fun hmem => ?_⟩
  have hk₀_ndvd : ¬ p ∣ k₀ := by
    intro hd
    have hps : p ^ (s + 1) ∣ k₀ * p ^ s := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    -- Wait: if p ∣ k₀ then k₀ * p^s IS in a higher layer which is empty!
    have hpos : 0 < k₀ * p ^ s := (inside _ hmem).1
    have hle : k₀ * p ^ s ≤ M := (inside _ hmem).2
    let v := padicValNat p (k₀ * p ^ s)
    have hv_ge : s + 1 ≤ v := (padicValNat_dvd_iff_le hpos.ne').mp hps
    have hv_le : v ≤ r := by
      by_contra hgt
      have hdv : p ^ (r + 1) ∣ k₀ * p ^ s := (padicValNat_dvd_iff_le hpos.ne').mpr (by omega)
      exact hsmall.not_ge ((Nat.le_of_dvd hpos hdv).trans hle)
    have hvdv : p ^ v ∣ k₀ * p ^ s := (padicValNat_dvd_iff_le hpos.ne').mpr le_rfl
    have hvndv : ¬ p ∣ ((k₀ * p ^ s) / p ^ v) := by
      intro hd2
      have hnext : p ^ (v + 1) ∣ k₀ * p ^ s := by
        rw [pow_succ', ← Nat.div_mul_cancel hvdv]
        exact Nat.mul_dvd_mul_right hd2 (p ^ v)
      have := (padicValNat_dvd_iff_le hpos.ne').mp hnext
      omega
    have hvin : (k₀ * p ^ s) / p ^ v ∈ vpLayer A p v :=
      mem_filter.mpr ⟨(mem_cofactorSet (pow_pos hp.pos v)).mpr
        (by rwa [Nat.div_mul_cancel hvdv]), hvndv⟩
    rw [habove v (mem_Icc.mpr ⟨hv_ge, hv_le⟩)] at hvin
    simp at hvin
  have hkin : k₀ ∈ vpLayer A p s :=
    mem_filter.mpr ⟨(mem_cofactorSet (pow_pos hp.pos s)).mpr hmem, hk₀_ndvd⟩
  rw [hempty] at hkin
  simp at hkin

/-- In `ZMod 2`, every odd integer satisfies `j⁻¹ = 1`, so the reciprocal sum over any
set of odd integers equals its cardinality mod `2`. -/
theorem v2_layer_sum_eq_card {S : Finset ℕ} (hodd : ∀ j ∈ S, ¬ 2 ∣ j) :
    (∑ j ∈ S, (j : ZMod 2)⁻¹) = (S.card : ZMod 2) := by
  calc
    ∑ j ∈ S, (j : ZMod 2)⁻¹ = ∑ _j ∈ S, (1 : ZMod 2) := by
      refine sum_congr rfl fun j hj => ?_
      have h1 : (j : ZMod 2) = 1 := by
        have hlt : j % 2 = 1 := by have := hodd j hj; omega
        rw [← ZMod.natCast_mod, hlt, Nat.cast_one]
      rw [h1, inv_one]
    _ = (S.card : ZMod 2) := by simp

/-- Whenever all higher `v_2` layers `s < t ≤ k` are empty, `vpLayer A 2 s` has EVEN cardinality. -/
theorem v2_cascade_card_even (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (hsmall : M < 2 ^ (k + 1)) (one : mass A = 1) (hs1 : 1 ≤ s) (hsk : s < k)
    (habove : ∀ t ∈ Icc (s + 1) k, vpLayer A 2 t = ∅) :
    Even (vpLayer A 2 s).card := by
  have hzero := vp_cascade_step Nat.prime_two inside hsmall one hs1 hsk habove
  rw [v2_layer_sum_eq_card (fun _ hj => vpLayer_not_dvd (by decide) hj)] at hzero
  have hdvd : 2 ∣ (vpLayer A 2 s).card := (ZMod.natCast_eq_zero_iff _ 2).mp hzero
  exact even_iff_two_dvd.mpr hdvd

/-- For `L = M / 3` and `2^k ≤ M < 2^(k+1)` (`k ≥ 2`), the `v_2 = k - 1` layer contains a
UNIQUE odd multiple of `2^(k-1)`: `2^(k-1)` when `M < 3 * 2^(k-1)`, and `3 * 2^(k-1)` when
`3 * 2^(k-1) ≤ M`. -/
theorem v2_second_top_layer_unique (hk : 2 ≤ k)
    (hlo : 2 ^ k ≤ M) (hhi : M < 2 ^ (k + 1)) :
    ∃ m : ℕ, m = (if M < 3 * 2 ^ (k - 1) then 2 ^ (k - 1) else 3 * 2 ^ (k - 1)) ∧
      m ∈ Ioc (M / 3) M ∧
      ∀ n ∈ Ioc (M / 3) M, 2 ^ (k - 1) ∣ n → ¬ 2 ^ k ∣ n → n = m := by
  have hp1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hp2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
    rw [pow_succ', hp1]; ring
  set w := 2 ^ (k - 1)
  have hw_pos : 0 < w := pow_pos (by decide) _
  by_cases hcase : M < 3 * w
  · refine ⟨w, by simp [hcase], ?_, ?_⟩
    · refine mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n hn hd1 hd2
      obtain ⟨hnl, hnh⟩ := mem_Ioc.mp hn
      obtain ⟨j, rfl⟩ := hd1
      have hj_odd : ¬ 2 ∣ j := fun h2 => hd2 (by
        rw [hp1]; exact Nat.mul_dvd_mul_right h2 w |>.trans (by rw [mul_comm]))
      have hj_pos : 1 ≤ j := by
        by_contra h0; have : j = 0 := by omega
        subst this; simp at hnl
      have hj_lt3 : j < 3 := by
        by_contra hge
        have : 3 * w ≤ w * j := by rw [mul_comm w j]; exact Nat.mul_le_mul_right w (by omega)
        omega
      have : j = 1 := by omega
      simp [this]
  · refine ⟨3 * w, by simp [hcase], ?_, ?_⟩
    · refine mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n hn hd1 hd2
      obtain ⟨hnl, hnh⟩ := mem_Ioc.mp hn
      obtain ⟨j, rfl⟩ := hd1
      have hj_odd : ¬ 2 ∣ j := fun h2 => hd2 (by
        rw [hp1]; exact Nat.mul_dvd_mul_right h2 w |>.trans (by rw [mul_comm]))
      have hj_gt1 : 1 < j := by
        by_contra hle
        have : w * j ≤ w := by
          calc w * j ≤ w * 1 := Nat.mul_le_mul_left w (by omega)
          _ = w := mul_one w
        omega
      have hj_lt4 : j < 4 := by
        by_contra hge
        have : 4 * w ≤ w * j := by rw [mul_comm w j]; exact Nat.mul_le_mul_right w (by omega)
        omega
      have : j = 3 := by omega
      rw [this, mul_comm]

/-- Top-two-layer `v_2` cascade: for ANY `A ⊆ Ioc (M / 3) M` with `mass A = 1` and
`2^k ≤ M < 2^(k+1)` (`k ≥ 2`), BOTH `vpLayer A 2 k = ∅` AND `vpLayer A 2 (k - 1) = ∅`,
and both `2^k` and the unique odd multiple of `2^(k-1)` are forced omitted from `A`! -/
theorem v2_top_two_layers_empty (hk : 2 ≤ k) (hlo : 2 ^ k ≤ M) (hhi : M < 2 ^ (k + 1))
    (hsub : A ⊆ Ioc (M / 3) M) (one : mass A = 1) :
    vpLayer A 2 k = ∅ ∧
    vpLayer A 2 (k - 1) = ∅ ∧
    2 ^ k ∉ A ∧
    (if M < 3 * 2 ^ (k - 1) then 2 ^ (k - 1) else 3 * 2 ^ (k - 1)) ∉ A := by
  have inside : ∀ n ∈ A, 0 < n ∧ n ≤ M := fun n hn => by
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (hsub hn)
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) hl, hr⟩
  obtain ⟨hm0_mem, huniq0⟩ := two_pow_unique_in_third_interval (by omega : 1 ≤ k) hlo hhi
  have h2k_not : 2 ^ k ∉ A :=
    unique_top_prime_power_in_Ioc Nat.prime_two (by omega : 1 ≤ k) hsub one hhi hm0_mem
      (dvd_refl _) huniq0
  have hLk_empty : vpLayer A 2 k = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    have hmem := (mem_cofactorSet (pow_pos (by decide : 0 < 2) k)).mp (mem_filter.mp hj).1
    have heq := huniq0 _ (hsub hmem) (dvd_mul_left _ _)
    exact h2k_not (heq ▸ hmem)
  have habove : ∀ t ∈ Icc (k - 1 + 1) k, vpLayer A 2 t = ∅ := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    have : t = k := by omega
    rw [this]; exact hLk_empty
  obtain ⟨m, hm_def, _, huniq1⟩ := v2_second_top_layer_unique hk hlo hhi
  have hsucc : k - 1 + 1 = k := by omega
  have huniq1' : ∀ n ∈ Ioc (M / 3) M, 2 ^ (k - 1) ∣ n → ¬ 2 ^ (k - 1 + 1) ∣ n → n = m := by
    simpa [hsucc] using huniq1
  let k₀ : ℕ := if M < 3 * 2 ^ (k - 1) then 1 else 3
  have hm_eq : m = k₀ * 2 ^ (k - 1) := by
    rw [hm_def]; dsimp only [k₀]; split_ifs <;> ring
  obtain ⟨hLm1_empty, hm_not⟩ := vp_cascade_unique_omitted Nat.prime_two hsub hhi one
    (by omega : 1 ≤ k - 1) (by omega : k - 1 < k) habove (k₀ := k₀) (hm_eq ▸ huniq1')
  exact ⟨hLk_empty, hLm1_empty, h2k_not, by rw [← hm_eq] at hm_not; rwa [hm_def] at hm_not⟩

/-- Third-layer `v_2` cascade (low branch): when `2^k ≤ M < 5 * 2^(k-2)` (`k ≥ 3`),
`3 * 2^(k-2)` is the unique odd multiple of `2^(k-2)` in `Ioc (M / 3) M`, forcing
`vpLayer A 2 (k - 2) = ∅` and `3 * 2^(k-2) ∉ A`. -/
theorem v2_third_top_layer_empty_low (hk : 3 ≤ k)
    (hlo : 2 ^ k ≤ M) (hhi : M < 5 * 2 ^ (k - 2))
    (hsub : A ⊆ Ioc (M / 3) M) (one : mass A = 1) :
    vpLayer A 2 (k - 2) = ∅ ∧ 3 * 2 ^ (k - 2) ∉ A := by
  set u := 2 ^ (k - 2)
  have hu_pos : 0 < u := pow_pos (by decide) _
  have hp1 : 2 ^ (k - 1) = 2 * u := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, pow_succ']
  have hp2 : 2 ^ k = 4 * u := by
    have : k = (k - 1) + 1 := by omega
    rw [this, pow_succ', hp1]; ring
  have hp3 : 2 ^ (k + 1) = 8 * u := by rw [pow_succ', hp2]; ring
  have hhi_full : M < 2 ^ (k + 1) := by omega
  obtain ⟨hLk, hLm1, _, _⟩ := v2_top_two_layers_empty (by omega : 2 ≤ k) hlo hhi_full hsub one
  have habove : ∀ t ∈ Icc (k - 2 + 1) k, vpLayer A 2 t = ∅ := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    have hcases : t = k - 1 ∨ t = k := by omega
    rcases hcases with rfl | rfl
    · exact hLm1
    · exact hLk
  have huniq : ∀ n ∈ Ioc (M / 3) M, u ∣ n → ¬ 2 ^ (k - 2 + 1) ∣ n → n = 3 * u := by
    intro n hn hd1 hd2
    obtain ⟨hnl, hnh⟩ := mem_Ioc.mp hn
    obtain ⟨j, rfl⟩ := hd1
    have hsucc_eq : 2 ^ (k - 2 + 1) = 2 * u := by rw [pow_succ']
    have hj_odd : ¬ 2 ∣ j := fun h2 => hd2 (by
      rw [hsucc_eq]; obtain ⟨t, rfl⟩ := h2; exact ⟨t, by ring⟩)
    have hj_gt1 : 1 < j := by
      by_contra hle
      have : u * j ≤ u := by
        calc u * j ≤ u * 1 := Nat.mul_le_mul_left u (by omega)
        _ = u := mul_one u
      omega
    have hj_lt5 : j < 5 := by
      by_contra hge
      have : 5 * u ≤ u * j := by rw [mul_comm u j]; exact Nat.mul_le_mul_right u (by omega)
      omega
    have : j = 3 := by omega
    rw [this, mul_comm]
  exact vp_cascade_unique_omitted Nat.prime_two hsub hhi_full one
    (by omega : 1 ≤ k - 2) (by omega : k - 2 < k) habove (k₀ := 3) huniq

/-! ## Part 3: Non-Mass Rigidity & Self-Collision Contradictions -/

/-- Fundamental non-mass rigidity theorem: if `E₀` is any set of forced omissions
(`∀ n ∈ E₀, n ∉ A`) containing two adjacent integers `n, n + 1 ∈ Ioc L M`, then NO
gap-≤2 set `A` can exist (completely independent of `B_max`!). -/
theorem adjacent_forced_omission_contradiction {E₀ : Finset ℕ}
    (hgap : ∀ n ∈ Ioc L M, n + 1 ∈ Ioc L M → n ∈ A ∨ n + 1 ∈ A)
    (hforced : ∀ n ∈ E₀, n ∉ A)
    {n : ℕ} (hn1 : n ∈ E₀) (hn2 : n + 1 ∈ E₀)
    (hi1 : n ∈ Ioc L M) (hi2 : n + 1 ∈ Ioc L M) :
    False := by
  rcases hgap n hi1 hi2 with h | h
  · exact hforced n hn1 h
  · exact hforced (n + 1) hn2 h

/-- Endpoint forced omission contradiction: if `L + 1 ∈ E₀` (when `L + 1 ∈ A`) or
`M ∈ E₀` (when `M ∈ A`), immediate contradiction. -/
theorem endpoint_forced_omission_contradiction {E₀ : Finset ℕ}
    (hforced : ∀ n ∈ E₀, n ∉ A)
    (hend : (L + 1 ∈ A ∧ L + 1 ∈ E₀) ∨ (M ∈ A ∧ M ∈ E₀)) :
    False := by
  rcases hend with ⟨ha, he⟩ | ⟨ha, he⟩
  · exact hforced (L + 1) he ha
  · exact hforced M he ha

/-- Union form for `E₀ = MF₀ ∪ E_pp`: an adjacent pair anywhere in `MF₀ ∪ E_pp`
(whether `F₀×F₀`, `F₀×E_pp`, or `E_pp×E_pp`) immediately yields `False`. -/
theorem union_forced_omission_contradiction {MF₀ Epp : Finset ℕ}
    (hgap : ∀ n ∈ Ioc L M, n + 1 ∈ Ioc L M → n ∈ A ∨ n + 1 ∈ A)
    (hf0 : ∀ n ∈ MF₀, n ∉ A) (hpp : ∀ n ∈ Epp, n ∉ A)
    {n : ℕ} (hn1 : n ∈ MF₀ ∪ Epp) (hn2 : n + 1 ∈ MF₀ ∪ Epp)
    (hi1 : n ∈ Ioc L M) (hi2 : n + 1 ∈ Ioc L M) :
    False := by
  have hall : ∀ m ∈ MF₀ ∪ Epp, m ∉ A := fun m hm => by
    rcases mem_union.mp hm with h | h
    · exact hf0 m h
    · exact hpp m h
  exact adjacent_forced_omission_contradiction hgap hall hn1 hn2 hi1 hi2

/-- Empty-row prime forced omission: if `q` is prime, `M < q^2`, and no nonempty subset
of `J_q` has reciprocal sum `0` in `ZMod q`, then every multiple of `q` in `Ioc L M`
is forced omitted from `A`. -/
theorem empty_row_multiple_forced_omitted (hq : q.Prime)
    (hsub : A ⊆ Ioc L M) (one : mass A = 1) (hsmall : M < q ^ 2)
    (hempty : ∀ S ⊆ (Icc (L / q + 1) (M / q)).filter (fun j => ¬ q ∣ j),
      S.Nonempty → (∑ j ∈ S, (j : ZMod q)⁻¹) ≠ 0) :
    ∀ n ∈ Ioc L M, q ∣ n → n ∉ A := by
  have hempty' : ∀ S ⊆ (Icc (L / q ^ 1 + 1) (M / q ^ 1)).filter (fun j => ¬ q ∣ j),
      S.Nonempty → (∑ j ∈ S, (j : ZMod q)⁻¹) ≠ 0 := by simpa using hempty
  simpa using (empty_top_layer_forced_omission hq le_rfl hsub one hsmall hempty').2

/-- Rigorous algebraic obstruction for `F₀ × {p^2 - 1}`: for any `p ≥ 2` and any prime
`q > p + 1`, `q` NEVER divides `p^2 - 1 = (p - 1)(p + 1)`. Hence for large `M`,
forced prime squares `p^2 ∈ E_pp` can only collide with `F₀` at `p^2 + 1`. -/
theorem p_sq_minus_one_not_div_by_large_prime (hp : 2 ≤ p) (hq : q.Prime) (hgt : p + 1 < q) :
    ¬ q ∣ (p ^ 2 - 1) := by
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have : (p - 1) * (p + 1) + 1 = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
    omega
  rw [hfac]
  intro hdvd
  rcases hq.dvd_mul.mp hdvd with h1 | h2
  · exact (by omega : ¬ q ≤ p - 1) (Nat.le_of_dvd (by omega) h1)
  · exact (by omega : ¬ q ≤ p + 1) (Nat.le_of_dvd (by omega) h2)

/-- Disjointness of `MF₀` and top prime-power omissions: if `q > √M` is prime and
`m = k * p^e ≤ M` with `M.sqrt < p^e` and `M < p^(e+1)` (`p ≠ q`), then `q ∤ m`. -/
theorem large_prime_not_dvd_top_pp (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hq_big : M.sqrt < q) (hpe_big : M.sqrt < p ^ e) {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ M)
    (hdvd_pe : p ^ e ∣ m) :
    ¬ q ∣ m := by
  intro hdvd_q
  have hcop : Nat.Coprime (p ^ e) q :=
    Nat.Coprime.pow_left e ((Nat.coprime_primes hp hq).mpr hne)
  have hprod : p ^ e * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hdvd_pe hdvd_q
  have hgt : M < p ^ e * q := by
    have h1 : M.sqrt + 1 ≤ p ^ e := Nat.succ_le_of_lt hpe_big
    have h2 : M.sqrt + 1 ≤ q := Nat.succ_le_of_lt hq_big
    have hsq : M < (M.sqrt + 1) * (M.sqrt + 1) := Nat.lt_succ_sqrt M
    exact hsq.trans_le (Nat.mul_le_mul h1 h2)
  exact hgt.not_ge ((Nat.le_of_dvd hm_pos hprod).trans hm_le)

/-- Generalization of `high_band_rows_disjoint`: for ANY distinct primes `p ≠ q` and
exponents `s, t` with `p^s > √M` and `q^t > √M`, the layers `(Ioc L M).filter (p^s ∣ ·)`
and `(Ioc L M).filter (q^t ∣ ·)` are completely pairwise disjoint. -/
theorem prime_power_layers_disjoint (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hps : M.sqrt < p ^ s) (hqt : M.sqrt < q ^ t) :
    Disjoint ((Ioc L M).filter (p ^ s ∣ ·)) ((Ioc L M).filter (q ^ t ∣ ·)) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  obtain ⟨hni, hd1⟩ := mem_filter.mp hn1
  obtain ⟨_, hd2⟩ := mem_filter.mp hn2
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hni).1
  have hle : n ≤ M := (mem_Ioc.mp hni).2
  have hcop : Nat.Coprime (p ^ s) (q ^ t) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow s t
  have hprod : p ^ s * q ^ t ∣ n := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hgt : M < p ^ s * q ^ t := by
    have hsq : M < (M.sqrt + 1) * (M.sqrt + 1) := Nat.lt_succ_sqrt M
    exact hsq.trans_le (Nat.mul_le_mul (Nat.succ_le_of_lt hps) (Nat.succ_le_of_lt hqt))
  exact hgt.not_ge ((Nat.le_of_dvd hpos hprod).trans hle)

/-- Top layers of ANY two distinct primes with `p * q < M` are 100% pairwise disjoint
(in particular, all top layers of primes `p, q ≤ √M` never intersect!). -/
theorem top_layers_pairwise_disjoint (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpq : p * q < M) (hpr : M < p ^ (r + 1)) (hqs : M < q ^ (s + 1)) :
    Disjoint ((Ioc L M).filter (p ^ r ∣ ·)) ((Ioc L M).filter (q ^ s ∣ ·)) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  obtain ⟨hni, hd1⟩ := mem_filter.mp hn1
  obtain ⟨_, hd2⟩ := mem_filter.mp hn2
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hni).1
  have hle : n ≤ M := (mem_Ioc.mp hni).2
  have hcop : Nat.Coprime (p ^ r) (q ^ s) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow r s
  have hprod : p ^ r * q ^ s ∣ n := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hgt_mul : M * M < (p ^ r * q ^ s) * (p * q) := by
    have h1 : M < p ^ r * p := by simpa [pow_succ] using hpr
    have h2 : M < q ^ s * q := by simpa [pow_succ] using hqs
    have := Nat.mul_lt_mul'' h1 h2
    calc
      M * M < (p ^ r * p) * (q ^ s * q) := this
      _ = (p ^ r * q ^ s) * (p * q) := by ring
  have hle_mul : (p ^ r * q ^ s) * (p * q) ≤ M * M :=
    Nat.mul_le_mul ((Nat.le_of_dvd hpos hprod).trans hle) hpq.le
  exact hgt_mul.not_ge hle_mul

/-! ## Part 4: Near-Parity Repair Feasibility & Mass Bounds -/

/-- At `p = 2`, ANY nonempty set `J` of odd integers can hit ANY target `c : ZMod 2`
by omitting at most `1` element (since every odd element has inverse `1` in `ZMod 2`). -/
theorem v2_single_omission_hits_any_target {J : Finset ℕ} (hodd : ∀ j ∈ J, ¬ 2 ∣ j)
    (hne : J.Nonempty) (c : ZMod 2) :
    ∃ T ⊆ J, T.card ≤ 1 ∧ (∑ j ∈ J \ T, (j : ZMod 2)⁻¹) = (∑ j ∈ J, (j : ZMod 2)⁻¹) - c := by
  by_cases hc : c = 0
  · exact ⟨∅, empty_subset _, by simp, by simp [hc]⟩
  · have hc1 : c = 1 := by
      have hval := ZMod.val_lt c
      have hne0 : c.val ≠ 0 := fun h0 => hc (by rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero])
      have : c.val = 1 := by omega
      rw [← ZMod.natCast_zmod_val c, this, Nat.cast_one]
    obtain ⟨k, hk⟩ := hne
    refine ⟨{k}, singleton_subset_iff.mpr hk, by simp, ?_⟩
    have hsum := sum_sdiff (singleton_subset_iff.mpr hk) (f := fun j : ℕ => (j : ZMod 2)⁻¹)
    have hkinv : (k : ZMod 2)⁻¹ = 1 := by
      have hlt : k % 2 = 1 := by have := hodd k hk; omega
      rw [← ZMod.natCast_mod, hlt, Nat.cast_one, inv_one]
    rw [sum_singleton, hkinv] at hsum
    rw [hc1]
    exact eq_sub_of_add_eq hsum

/-- For an odd prime `p` (`p ≥ 3`), whenever a cofactor interval `Icc l b` contains at
least `2 * p` consecutive integers (`l + 2 * p ≤ b + 1`), ANY target `c : ZMod p` can be
achieved by omitting at most `1` EVEN element coprime to `p`. -/
theorem even_single_omission_of_consecutive_ge_2p (hp : p.Prime) (hp3 : 3 ≤ p)
    {l b : ℕ} (hlen : l + 2 * p ≤ b + 1) (c : ZMod p) :
    let J_even := (Icc l b).filter (fun k => 2 ∣ k ∧ ¬ p ∣ k)
    ∃ T ⊆ J_even, T.card ≤ 1 ∧
      (∑ k ∈ J_even \ T, (k : ZMod p)⁻¹) = (∑ k ∈ J_even, (k : ZMod p)⁻¹) - c := by
  intro J_even
  have : Fact p.Prime := ⟨hp⟩
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
  let a : ℕ := (l + 1) / 2
  let c' : ZMod p := 2 * c
  by_cases hc : c = 0
  · exact ⟨∅, empty_subset _, by simp, by simp [hc]⟩
  · have hc' : c' ≠ 0 := mul_ne_zero h2nz hc
    obtain ⟨m, hm_ico, hm_ndvd, hm_inv⟩ := exists_inv_eq_in_consecutive hp a hc'
    obtain ⟨hm_lo, hm_hi⟩ := mem_Ico.mp hm_ico
    have h2m_lo : l ≤ 2 * m := by omega
    have h2m_hi : 2 * m ≤ b := by omega
    have h2m_ndvd : ¬ p ∣ (2 * m) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h2 | hm
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact hm_ndvd hm
    have h2m_mem : 2 * m ∈ J_even :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h2m_lo, h2m_hi⟩, dvd_mul_right 2 m, h2m_ndvd⟩
    have h2m_inv : ((2 * m : ℕ) : ZMod p)⁻¹ = c := by
      push_cast
      rw [mul_inv, hm_inv]
      dsimp only [c']
      rw [← mul_assoc, inv_mul_cancel₀ h2nz, one_mul]
    refine ⟨{2 * m}, singleton_subset_iff.mpr h2m_mem, by simp, ?_⟩
    have hsum := sum_sdiff (singleton_subset_iff.mpr h2m_mem) (f := fun j : ℕ => (j : ZMod p)⁻¹)
    rw [sum_singleton, h2m_inv] at hsum
    exact eq_sub_of_add_eq hsum

/-- Near-parity gap preservation: if `E_odd` contains no adjacent pair, `O_even` contains
only even integers, and no element of `O_even` is adjacent to any element of `E_odd`, then
`E_odd ∪ O_even` contains NO adjacent pair (so gap `≤ 2` is strictly preserved). -/
theorem near_parity_no_adjacent_omissions {E_odd O_even : Finset ℕ}
    (hodd_noadj : ∀ n ∈ E_odd, n + 1 ∉ E_odd)
    (heven : ∀ n ∈ O_even, 2 ∣ n)
    (hsep : ∀ n ∈ E_odd, n + 1 ∉ O_even ∧ (1 ≤ n → n - 1 ∉ O_even)) :
    ∀ n ∈ E_odd ∪ O_even, n + 1 ∉ E_odd ∪ O_even := by
  intro n hn hnext
  rcases mem_union.mp hn with h1 | h1 <;> rcases mem_union.mp hnext with h2 | h2
  · exact hodd_noadj n h1 h2
  · exact (hsep n h1).1 h2
  · have hge1 : 1 ≤ n + 1 := by omega
    have := (hsep (n + 1) h2).2 hge1
    simpa using this h1
  · exact even_omissions_no_adjacent heven h1 h2

/-- Total mass bound for the near-parity repair construction combining `E_pp`, high-band
omissions `O_high`, and small-prime carry repairs `O_small`. -/
theorem near_parity_repair_mass_le {Epp O_high O_small : Finset ℕ} :
    reciprocalMass (Epp ∪ O_high ∪ O_small) ≤
      reciprocalMass Epp + reciprocalMass O_high + reciprocalMass O_small := by
  calc
    reciprocalMass (Epp ∪ O_high ∪ O_small)
        ≤ reciprocalMass (Epp ∪ O_high) + reciprocalMass O_small :=
          reciprocalMass_union_le _ _
    _ ≤ reciprocalMass Epp + reciprocalMass O_high + reciprocalMass O_small := by
          have := reciprocalMass_union_le Epp O_high
          linarith

/-- Small-prime carry-tower repair mass bound: if each prime `p ∈ S` has at most
`Nat.log 2 M` layers in `(L, M]` and each layer `(p, s)` omits at most `1` element
in `(L, M]`, then the total omitted mass for ALL layers of ALL `p ∈ S` is at most
`(|S| * Nat.log 2 M) / (L + 1)`. -/
theorem small_prime_repair_mass_le {S : Finset ℕ} {O : ℕ → ℕ → Finset ℕ}
    (hsub : ∀ p ∈ S, ∀ s ∈ Icc 1 (Nat.log 2 M), O p s ⊆ Ioc L M)
    (hcard : ∀ p ∈ S, ∀ s ∈ Icc 1 (Nat.log 2 M), (O p s).card ≤ 1) :
    reciprocalMass (S.biUnion (fun p => (Icc 1 (Nat.log 2 M)).biUnion (fun s => O p s))) ≤
      ((S.card : ℝ) * (Nat.log 2 M : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
  have hsingle : ∀ T : Finset ℕ, T ⊆ Ioc L M →
      reciprocalMass T ≤ (T.card : ℝ) / ((L + 1 : ℕ) : ℝ) := by
    intro T hT
    unfold reciprocalMass
    calc
      ∑ n ∈ T, (1 : ℝ) / (n : ℝ)
          ≤ ∑ _n ∈ T, (1 : ℝ) / ((L + 1 : ℕ) : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            have hge : L + 1 ≤ n := Nat.succ_le_of_lt (mem_Ioc.mp (hT hn)).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
      _ = (T.card : ℝ) / ((L + 1 : ℕ) : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
  calc
    reciprocalMass (S.biUnion (fun p => (Icc 1 (Nat.log 2 M)).biUnion (fun s => O p s)))
        ≤ ∑ p ∈ S, reciprocalMass ((Icc 1 (Nat.log 2 M)).biUnion (fun s => O p s)) :=
          reciprocalMass_biUnion_le _ _
    _ ≤ ∑ p ∈ S, ∑ s ∈ Icc 1 (Nat.log 2 M), reciprocalMass (O p s) :=
          sum_le_sum fun p _ => reciprocalMass_biUnion_le _ _
    _ ≤ ∑ p ∈ S, ∑ _s ∈ Icc 1 (Nat.log 2 M), (1 : ℝ) / ((L + 1 : ℕ) : ℝ) := by
          refine sum_le_sum fun p hp => sum_le_sum fun s hs => ?_
          refine (hsingle (O p s) (hsub p hp s hs)).trans ?_
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard p hp s hs) (by positivity)
    _ = ((S.card : ℝ) * (Nat.log 2 M : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div]
          ring

end
end Erdos287.Scheme22GlobalCarry
