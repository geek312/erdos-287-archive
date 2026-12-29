import Erdos287PrimeTheory.Scheme19ActualHarmonic

namespace Erdos287PrimeTheory.Scheme22HighTypeI
open Finset Filter Real
open Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open Erdos287PrimeTheory.Scheme19Actual Erdos287PrimeTheory.Chen
open Erdos287
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1700000

/-- Pure convolution part of `shortPart`, with the `2 * smallMu` atom stripped. -/
def convPart (U k : ℕ) : ℤ :=
  - ∑ a ∈ k.divisors with a ≤ U^2, (smallMu U * smallMu U) a

/-- A natural number is `U`-rough when every prime factor exceeds `U`. -/
def IsRough (U k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ k → U < p

/-- The `U`-smooth part of `k`: product of prime powers `p^{v_p(k)}` with `p ≤ U`. -/
def smoothPart (U k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors with p ≤ U, p ^ k.factorization p

/-- The `U`-rough part of `k`: product of prime powers `p^{v_p(k)}` with `U < p`. -/
def roughPart (U k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors with U < p, p ^ k.factorization p

/-- Tightened local cap on `|convPart U k|`, depending only on `smoothPart U k`. -/
def smoothCap (U k : ℕ) : ℝ :=
  if smoothPart U k ≤ U then 1 else tau (smoothPart U k) ^ 2

/-- For every `N ≥ 1`, the cutoff `cutU N = ⌊(2N)^{1/10000}⌋₊` is at least `1`. -/
theorem actualCut_U_ge_one (s : Predicates) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ (actualCut s N).U := by
  change 1 ≤ cutU N
  unfold cutU
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) (by norm_num)

/-- Decomposition of `shortPart` into its atom and its pure convolution part. -/
theorem shortPart_eq_add_convPart (U k : ℕ) :
    shortPart U k = 2 * smallMu U k + convPart U k := by
  unfold shortPart convPart
  ring

/-- Above `U`, the `2 * smallMu` atom vanishes and only `convPart` remains. -/
theorem shortPart_eq_convPart_of_gt {U k : ℕ} (hk : U < k) :
    shortPart U k = convPart U k := by
  rw [shortPart_eq_add_convPart]
  have h0 : smallMu U k = 0 := if_neg (not_le_of_gt hk)
  simp [h0]

/-- Factorization of a positive integer into its `U`-smooth and `U`-rough parts. -/
theorem smoothPart_mul_roughPart (U : ℕ) {k : ℕ} (hk : 0 < k) :
    smoothPart U k * roughPart U k = k := by
  unfold smoothPart roughPart
  have h1 : (∏ p ∈ k.primeFactors with p ≤ U, p ^ k.factorization p) *
      (∏ p ∈ k.primeFactors with ¬(p ≤ U), p ^ k.factorization p) =
      ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
    prod_filter_mul_prod_filter_not k.primeFactors (fun p => p ≤ U)
      (fun p => p ^ k.factorization p)
  have h2 : (k.primeFactors.filter (fun p => ¬(p ≤ U))) =
      k.primeFactors.filter (fun p => U < p) := by
    ext p
    simp [not_le]
  rw [h2] at h1
  rw [h1]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk.ne'

theorem smoothPart_pos (U k : ℕ) : 0 < smoothPart U k := by
  unfold smoothPart
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem roughPart_pos (U k : ℕ) : 0 < roughPart U k := by
  unfold roughPart
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem smoothPart_dvd (U : ℕ) {k : ℕ} (hk : 0 < k) : smoothPart U k ∣ k :=
  ⟨roughPart U k, (smoothPart_mul_roughPart U hk).symm⟩

theorem roughPart_dvd (U : ℕ) {k : ℕ} (hk : 0 < k) : roughPart U k ∣ k :=
  ⟨smoothPart U k, by rw [mul_comm, smoothPart_mul_roughPart U hk]⟩

theorem prime_dvd_smoothPart_le {U k p : ℕ} (hp : p.Prime) (hd : p ∣ smoothPart U k) :
    p ≤ U := by
  unfold smoothPart at hd
  obtain ⟨q, hq, hpd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hqU : q ≤ U := (mem_filter.mp hq).2
  have hpq : p ∣ q := hp.dvd_of_dvd_pow hpd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
  simpa [heq] using hqU

theorem isRough_roughPart (U k : ℕ) : IsRough U (roughPart U k) := by
  intro p hp hd
  unfold roughPart at hd
  obtain ⟨q, hq, hpd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hqU : U < q := (mem_filter.mp hq).2
  have hpq : p ∣ q := hp.dvd_of_dvd_pow hpd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
  simpa [heq] using hqU

theorem smoothPart_coprime_roughPart (U k : ℕ) :
    (smoothPart U k).Coprime (roughPart U k) := by
  apply Nat.coprime_of_dvd
  intro p hp hps hpr
  exact (not_lt_of_ge (prime_dvd_smoothPart_le hp hps)) (isRough_roughPart U k p hp hpr)

theorem smoothPart_of_rough {U k : ℕ} (hr : IsRough U k) : smoothPart U k = 1 := by
  unfold smoothPart
  apply prod_eq_one
  intro p hp
  have hpm := mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpm.1
  have hpd := Nat.dvd_of_mem_primeFactors hpm.1
  exact ((hr p hpp hpd).not_ge hpm.2).elim

theorem rough_of_smoothPart_eq_one {U k : ℕ} (hk : 0 < k) (hs : smoothPart U k = 1) :
    IsRough U k := by
  have heq : roughPart U k = k := by
    have h := smoothPart_mul_roughPart U hk
    rw [hs, one_mul] at h
    exact h
  rw [← heq]
  exact isRough_roughPart U k

theorem isRough_iff_smoothPart_eq_one {U k : ℕ} (hk : 0 < k) :
    IsRough U k ↔ smoothPart U k = 1 :=
  ⟨smoothPart_of_rough, rough_of_smoothPart_eq_one hk⟩

theorem smallMu_sq_eq_zero_of_not_smooth {U k a : ℕ} (hk : 0 < k)
    (ha : a ∣ k) (hns : ¬(a ∣ smoothPart U k)) :
    (smallMu U * smallMu U) a = 0 := by
  rw [mul_apply]
  apply sum_eq_zero
  intro x hx
  have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 ≤ U
  · by_cases h2 : x.2 ≤ U
    · exfalso
      have hx1c : x.1.Coprime (roughPart U k) := by
        apply Nat.coprime_of_dvd
        intro p hp hp1 hpr
        have hpx1 : p ≤ x.1 := Nat.le_of_dvd (Nat.pos_of_mul_pos_right
          (by rw [hmul]; exact Nat.pos_of_dvd_of_pos ha hk)) hp1
        exact (isRough_roughPart U k p hp hpr).not_ge (hpx1.trans h1)
      have hx2c : x.2.Coprime (roughPart U k) := by
        apply Nat.coprime_of_dvd
        intro p hp hp2 hpr
        have hpx2 : p ≤ x.2 := Nat.le_of_dvd (Nat.pos_of_mul_pos_left
          (by rw [hmul]; exact Nat.pos_of_dvd_of_pos ha hk)) hp2
        exact (isRough_roughPart U k p hp hpr).not_ge (hpx2.trans h2)
      have hac : a.Coprime (roughPart U k) := by
        rw [← hmul]
        exact hx1c.mul_left hx2c
      have had : a ∣ smoothPart U k * roughPart U k := by
        rwa [smoothPart_mul_roughPart U hk]
      exact hns (hac.dvd_of_dvd_mul_right had)
    · exact mul_eq_zero_of_right _ (if_neg h2)
  · exact mul_eq_zero_of_left (if_neg h1) _

/-- `convPart U k` depends only on the `U`-smooth part of `k`. -/
theorem convPart_eq_convPart_smoothPart (U : ℕ) {k : ℕ} (hk : 0 < k) :
    convPart U k = convPart U (smoothPart U k) := by
  unfold convPart
  congr 1
  have hsub : (smoothPart U k).divisors.filter (· ≤ U^2) ⊆
      k.divisors.filter (· ≤ U^2) := by
    intro a ha
    have hm := mem_filter.mp ha
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hm.1).1.trans (smoothPart_dvd U hk), hk.ne'⟩, hm.2⟩
  symm
  apply sum_subset hsub
  intro a ha hna
  have hm := mem_filter.mp ha
  have had : a ∣ k := (Nat.mem_divisors.mp hm.1).1
  have hns : ¬(a ∣ smoothPart U k) := fun h =>
    hna (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h, (smoothPart_pos U k).ne'⟩, hm.2⟩)
  exact smallMu_sq_eq_zero_of_not_smooth hk had hns

/-- For `k > U`, `shortPart U k` equals `convPart U (smoothPart U k)`. -/
theorem shortPart_eq_convPart_smoothPart {U k : ℕ} (hk : U < k) :
    shortPart U k = convPart U (smoothPart U k) := by
  rw [shortPart_eq_convPart_of_gt hk, convPart_eq_convPart_smoothPart U (Nat.zero_lt_of_lt hk)]

/-- Evaluation of `convPart` at `1` for `U ≥ 1`. -/
theorem convPart_one {U : ℕ} (hU : 1 ≤ U) : convPart U 1 = -1 := by
  unfold convPart
  have h1 : (1 : ℕ) ≤ U^2 := by nlinarith
  have hfilt : ((1 : ℕ).divisors.filter (· ≤ U^2)) = {1} := by
    simp [h1]
  rw [hfilt, sum_singleton, mul_apply]
  have ha : (1 : ℕ).divisorsAntidiagonal = {(1, 1)} := by decide
  rw [ha, sum_singleton]
  change -( (if 1 ≤ U then μ 1 else 0) * (if 1 ≤ U then μ 1 else 0) ) = -1
  simp [hU]

/-- Exact evaluation of `convPart` on any `U`-rough positive integer. -/
theorem convPart_of_rough {U k : ℕ} (hU : 1 ≤ U) (hk : 0 < k) (hr : IsRough U k) :
    convPart U k = -1 := by
  rw [convPart_eq_convPart_smoothPart U hk, smoothPart_of_rough hr, convPart_one hU]

/-- Exact simplification of `shortPart` on `U`-rough integers greater than `1`. -/
theorem shortPart_of_rough {U k : ℕ} (hU : 1 ≤ U) (hk : 1 < k) (hr : IsRough U k) :
    shortPart U k = -1 := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hUk : U < k := lt_of_lt_of_le (hr p hp hpd) (Nat.le_of_dvd (by omega) hpd)
  rw [shortPart_eq_convPart_of_gt hUk, convPart_of_rough hU (by omega) hr]

/-- Exact simplification of `shortPart` on `U`-rough integers greater than `U`. -/
theorem shortPart_of_rough_gt {U k : ℕ} (hU : 1 ≤ U) (hk : U < k) (hr : IsRough U k) :
    shortPart U k = -1 :=
  shortPart_of_rough hU (lt_of_le_of_lt hU hk) hr

/-- For `k ≤ U`, `convPart U k` collapses identically to `-μ k`. -/
theorem convPart_of_le {U k : ℕ} (hk : k ≤ U) : convPart U k = -μ k := by
  unfold convPart
  by_cases hz : k = 0
  · subst hz; simp
  have kp : 0 < k := Nat.pos_of_ne_zero hz
  have hfilt : (k.divisors.filter (· ≤ U^2)) = k.divisors := by
    apply filter_true_of_mem
    intro a ha
    have hal : a ≤ k := Nat.le_of_dvd kp (Nat.mem_divisors.mp ha).1
    have hU1 : 1 ≤ U := kp.trans_le hk
    have hUU : U ≤ U^2 := by nlinarith
    exact (hal.trans hk).trans hUU
  rw [hfilt]
  have hcongr : ∑ a ∈ k.divisors, (smallMu U * smallMu U) a =
      ∑ a ∈ k.divisors, (μ * μ) a := by
    apply sum_congr rfl
    intro a ha
    have hal : a ≤ U := (Nat.le_of_dvd kp (Nat.mem_divisors.mp ha).1).trans hk
    rw [mul_apply, mul_apply]
    apply sum_congr rfl
    intro x hx
    have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 kp
    have hx1 : x.1 ≤ U := (Nat.le_of_dvd ha_pos ⟨x.2, hmul.symm⟩).trans hal
    have hx2 : x.2 ≤ U := (Nat.le_of_dvd ha_pos ⟨x.1, by rw [mul_comm, hmul]⟩).trans hal
    change (if x.1 ≤ U then μ x.1 else 0) * (if x.2 ≤ U then μ x.2 else 0) = μ x.1 * μ x.2
    rw [if_pos hx1, if_pos hx2]
  rw [hcongr]
  have hzeta : ∑ a ∈ k.divisors, (μ * μ) a = ((μ * μ) * ζ) k := by
    rw [coe_mul_zeta_apply]
  rw [hzeta, mul_assoc, moebius_mul_coe_zeta, mul_one]

/-- When `smoothPart U k ≤ U`, `convPart U k = -μ (smoothPart U k)`. -/
theorem convPart_of_smoothPart_le {U k : ℕ} (hk : 0 < k) (hs : smoothPart U k ≤ U) :
    convPart U k = -μ (smoothPart U k) := by
  rw [convPart_eq_convPart_smoothPart U hk, convPart_of_le hs]

/-- When `U < k` and `smoothPart U k ≤ U`, `shortPart U k = -μ (smoothPart U k)`. -/
theorem shortPart_of_smoothPart_le {U k : ℕ} (hk : U < k) (hs : smoothPart U k ≤ U) :
    shortPart U k = -μ (smoothPart U k) := by
  rw [shortPart_eq_convPart_of_gt hk, convPart_of_smoothPart_le (Nat.zero_lt_of_lt hk) hs]

/-- When `U < k`, `smoothPart U k ≤ U`, and `smoothPart U k` is not squarefree,
`shortPart U k` vanishes identically. -/
theorem shortPart_of_smoothPart_not_sqf {U k : ℕ} (hk : U < k)
    (hs : smoothPart U k ≤ U) (hns : ¬Squarefree (smoothPart U k)) :
    shortPart U k = 0 := by
  rw [shortPart_of_smoothPart_le hk hs, moebius_eq_zero_of_not_squarefree hns, neg_zero]

/-- Sharp `U`-smooth divisor bound: `|convPart U k| ≤ tau (smoothPart U k)^2`. -/
theorem convPart_abs_le_tau_smooth_sq (U : ℕ) {k : ℕ} (hk : 0 < k) :
    |(convPart U k : ℝ)| ≤ tau (smoothPart U k) ^ 2 := by
  rw [convPart_eq_convPart_smoothPart U hk]
  set s := smoothPart U k
  have hs : 0 < s := smoothPart_pos U k
  unfold convPart
  rw [Int.cast_neg, abs_neg, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    ∑ a ∈ s.divisors with a ≤ U^2, |(((smallMu U * smallMu U) a : ℤ) : ℝ)|
        ≤ ∑ _a ∈ s.divisors with _a ≤ U^2, tau s := by
          apply sum_le_sum
          intro a ha
          have had : a ∣ s := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
          rw [mul_apply, Int.cast_sum]
          apply (abs_sum_le_sum_abs _ _).trans
          have h1 : ∑ x ∈ a.divisorsAntidiagonal, |((smallMu U x.1 * smallMu U x.2 : ℤ) : ℝ)| ≤
              ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := by
            apply sum_le_sum
            intro x _
            rw [Int.cast_mul, abs_mul]
            have hm1 : |(smallMu U x.1 : ℝ)| ≤ 1 := by
              change |((if x.1 ≤ U then μ x.1 else 0 : ℤ) : ℝ)| ≤ 1
              split
              · exact mu_bound x.1
              · norm_num
            have hm2 : |(smallMu U x.2 : ℝ)| ≤ 1 := by
              change |((if x.2 ≤ U then μ x.2 else 0 : ℤ) : ℝ)| ≤ 1
              split
              · exact mu_bound x.2
              · norm_num
            exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hm2
          apply h1.trans
          have hcard : (∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ)) = tau a := by
            rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), sum_const, nsmul_eq_mul, mul_one]
            rfl
          rw [hcard]
          exact tau_divides hs had
    _ ≤ ∑ _a ∈ s.divisors, tau s := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro _ _ _
          unfold tau; positivity
    _ = tau s ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
          unfold tau; ring

/-- Combined cap: `|convPart U k| ≤ 1` when `smoothPart U k ≤ U`, else `tau (smoothPart U k)^2`. -/
theorem convPart_abs_le_smoothCap (U : ℕ) {k : ℕ} (hk : 0 < k) :
    |(convPart U k : ℝ)| ≤ smoothCap U k := by
  unfold smoothCap
  split_ifs with hs
  · rw [convPart_of_smoothPart_le hk hs, Int.cast_neg, abs_neg]
    exact mu_bound (smoothPart U k)
  · exact convPart_abs_le_tau_smooth_sq U hk

/-- For `U < k`, `|shortPart U k| ≤ smoothCap U k`. -/
theorem shortPart_abs_le_smoothCap {U k : ℕ} (hk : U < k) :
    |(shortPart U k : ℝ)| ≤ smoothCap U k := by
  rw [shortPart_eq_convPart_of_gt hk]
  exact convPart_abs_le_smoothCap U (Nat.zero_lt_of_lt hk)

/-- `smoothCap U k` is always bounded by Scheme 19's `3 * tau k ^ 2`. -/
theorem smoothCap_le_three_tau_sq (U : ℕ) {k : ℕ} (hk : 0 < k) :
    smoothCap U k ≤ 3 * tau k ^ 2 := by
  have ht : 1 ≤ tau k := tau_pos hk
  have hts : tau (smoothPart U k) ≤ tau k := tau_divides hk (smoothPart_dvd U hk)
  have hts_nn : 0 ≤ tau (smoothPart U k) := by unfold tau; positivity
  unfold smoothCap
  split_ifs
  · nlinarith
  · nlinarith [pow_le_pow_left₀ hts_nn hts 2]

theorem smoothCap_nonneg (U k : ℕ) : 0 ≤ smoothCap U k := by
  unfold smoothCap
  split_ifs <;> positivity

/-- Pure convolution `TypeI` sum on `actualCut`. -/
def convTypeI (C : Cut) : ℕ → ℕ → ℤ := fun _ k => convPart C.U k

/-- The `U`-rough contribution to `convTypeI`. -/
def roughTerm (s : Predicates) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
    if D.Coprime (companion q / D) ∧ IsRough (actualCut s N).U (companion q / D) then
      -(u D * (μ D : ℝ))
    else 0

/-- The non-`U`-rough contribution to `convTypeI`. -/
def nonRoughTerm (s : Predicates) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
    if D.Coprime (companion q / D) ∧ ¬IsRough (actualCut s N).U (companion q / D) then
      u D * (μ D : ℝ) * (convPart (actualCut s N).U (smoothPart (actualCut s N).U (companion q / D)) : ℝ)
    else 0

/-- Middle non-rough contribution where `1 < smoothPart U k ≤ U`. -/
def smoothSmallTerm (s : Predicates) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
    if D.Coprime (companion q / D) ∧
        1 < smoothPart (actualCut s N).U (companion q / D) ∧
        smoothPart (actualCut s N).U (companion q / D) ≤ (actualCut s N).U then
      -(u D * (μ D : ℝ) * (μ (smoothPart (actualCut s N).U (companion q / D)) : ℝ))
    else 0

/-- Large-smooth contribution where `U < smoothPart U k`. -/
def smoothLargeTerm (s : Predicates) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
    if D.Coprime (companion q / D) ∧
        (actualCut s N).U < smoothPart (actualCut s N).U (companion q / D) then
      u D * (μ D : ℝ) * (convPart (actualCut s N).U (smoothPart (actualCut s N).U (companion q / D)) : ℝ)
    else 0

/-- Exact `U`-rough vs non-`U`-rough split of `convTypeI`. -/
theorem term_convPart_rough_split (s : Predicates) (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    term (actualCut s) (fun _ => u) convTypeI N =
      roughTerm s u N + nonRoughTerm s u N := by
  have hU : 1 ≤ (actualCut s N).U := actualCut_U_ge_one s hN
  unfold term applyRow convTypeI roughTerm nonRoughTerm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hp := (mem_filter.mp hq).2.pos
  have mp : 0 < companion q := by unfold companion; omega
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D hd
  have kp : 0 < companion q / D :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1) mp
  by_cases hco : D.Coprime (companion q / D)
  · by_cases hro : IsRough (actualCut s N).U (companion q / D)
    · rw [if_pos hco, if_pos ⟨hco, hro⟩, if_neg (fun h => h.2 hro), add_zero,
        convPart_of_rough hU kp hro]
      push_cast
      ring
    · rw [if_pos hco, if_neg (fun h => hro h.2), if_pos ⟨hco, hro⟩, zero_add,
        convPart_eq_convPart_smoothPart (actualCut s N).U kp]
  · simp [hco]

/-- Exact 3-way split of `convTypeI` by `smoothPart U k`:
`= 1` (`U`-rough, weight `-1`), `1 < k_s ≤ U` (weight `-μ k_s`), and `U < k_s`. -/
theorem term_convPart_three_split (s : Predicates) (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    term (actualCut s) (fun _ => u) convTypeI N =
      roughTerm s u N + smoothSmallTerm s u N + smoothLargeTerm s u N := by
  rw [term_convPart_rough_split s u hN, add_assoc]
  congr 1
  unfold nonRoughTerm smoothSmallTerm smoothLargeTerm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hp := (mem_filter.mp hq).2.pos
  have mp : 0 < companion q := by unfold companion; omega
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D hd
  have kp : 0 < companion q / D :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1) mp
  set U := (actualCut s N).U
  have hU1 : 1 ≤ U := actualCut_U_ge_one s hN
  set ks := smoothPart U (companion q / D)
  have hks_pos : 0 < ks := smoothPart_pos U (companion q / D)
  by_cases hco : D.Coprime (companion q / D)
  · by_cases h1 : ks = 1
    · have hro : IsRough U (companion q / D) := (isRough_iff_smoothPart_eq_one kp).mpr h1
      simp [hro, h1, show ¬(U < 1) by omega]
    · have hro : ¬IsRough U (companion q / D) := fun hr => h1 (smoothPart_of_rough hr)
      have hgt1 : 1 < ks := by omega
      by_cases hle : ks ≤ U
      · rw [if_pos ⟨hco, hro⟩, if_pos ⟨hco, hgt1, hle⟩,
          if_neg (fun h => (not_lt_of_ge hle) h.2), add_zero,
          convPart_of_le hle]
        push_cast
        ring
      · have hgtU : U < ks := lt_of_not_ge hle
        rw [if_pos ⟨hco, hro⟩, if_neg (fun h => hle h.2.2), if_pos ⟨hco, hgtU⟩, zero_add]
  · simp [hco]

/-- Pointwise identity: `typeI` splits identically into `firstAtom` and `convTypeI`. -/
theorem term_typeI_eq_atom_add_conv (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) :
    term (actualCut s) w typeI N =
      term (actualCut s) w firstAtom N + term (actualCut s) w convTypeI N := by
  unfold term applyRow
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D _
  by_cases hco : D.Coprime (companion q / D)
  · rw [if_pos hco, if_pos hco, if_pos hco]
    change w N D * (μ D : ℝ) * (shortPart (actualCut s N).U (companion q / D) : ℝ) =
      w N D * (μ D : ℝ) * ((2 * smallMu (actualCut s N).U (companion q / D) : ℤ) : ℝ) +
      w N D * (μ D : ℝ) * (convPart (actualCut s N).U (companion q / D) : ℝ)
    rw [shortPart_eq_add_convPart]
    push_cast
    ring
  · simp [hco]

/-- A function `high` preserves `shortSupport`. -/
theorem high_shortSupport {w : ℕ → ℕ → ℝ} (sup : shortSupport w) :
    shortSupport (high w) := by
  filter_upwards [sup] with N h D hd hne
  have hwne : w N D ≠ 0 := by
    intro hz
    apply hne
    unfold high
    simp [hz]
  exact h D hd hwne

/-- Under `shortSupport w`, `TypeI_high` equals `convTypeI` eventually:
the `2 * smallMu` atom vanishes identically on `D ≤ X^{4/7}`. -/
theorem typeI_high_eq_convPart_eventually (s : Predicates) {w : ℕ → ℕ → ℝ}
    (sup : shortSupport w) :
    ∀ᶠ N : ℕ in atTop,
      term (actualCut s) (high w) typeI N = term (actualCut s) (high w) convTypeI N := by
  filter_upwards [actual_atom_zero s (high_shortSupport sup)] with N hz
  rw [term_typeI_eq_atom_add_conv, hz, zero_add]

/-- Under `shortSupport w`, `TypeI_high` splits identically into `roughTerm` and `nonRoughTerm`. -/
theorem typeI_high_rough_split_eventually (s : Predicates) {w : ℕ → ℕ → ℝ}
    (sup : shortSupport w) :
    ∀ᶠ N : ℕ in atTop,
      term (actualCut s) (high w) typeI N =
        roughTerm s (high w N) N + nonRoughTerm s (high w N) N := by
  filter_upwards [typeI_high_eq_convPart_eventually s sup, eventually_ge_atTop 1] with N heq hN
  rw [heq]
  exact term_convPart_rough_split s (high w N) hN

/-- Under `shortSupport w`, `TypeI_high` admits the exact 3-way split. -/
theorem typeI_high_three_split_eventually (s : Predicates) {w : ℕ → ℕ → ℝ}
    (sup : shortSupport w) :
    ∀ᶠ N : ℕ in atTop,
      term (actualCut s) (high w) typeI N =
        roughTerm s (high w N) N + smoothSmallTerm s (high w N) N +
          smoothLargeTerm s (high w N) N := by
  filter_upwards [typeI_high_eq_convPart_eventually s sup, eventually_ge_atTop 1] with N heq hN
  rw [heq]
  exact term_convPart_three_split s (high w N) hN

/-- Quotient range for `k = (2q - 1) / D` when `D > ceilingD N`. -/
def highKCap (N : ℕ) : ℕ := ⌊2 * (N : ℝ) / ceilingD N⌋₊

/-- Exact `k`-swapped representation of any row sum `∑ q ∈ band N, ∑ D ∣ m, ...`
whose weight vanishes for `D ≤ ceilingD N`. -/
theorem row_k_swap (u : ℕ → ℝ) (f : ℕ → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (hsupp : ∀ D : ℕ, (D : ℝ) ≤ ceilingD N → u D = 0) :
    (∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
        if D.Coprime (companion q / D) then u D * (μ D : ℝ) * (f (companion q / D) : ℝ) else 0) =
      ∑ k ∈ Icc 1 (highKCap N), (f k : ℝ) *
        ∑ q ∈ hits N k,
          if (companion q / k).Coprime k then u (companion q / k) * (μ (companion q / k) : ℝ) else 0 := by
  have hcp : 0 < ceilingD N := by unfold ceilingD; positivity
  have hrow (q : ℕ) (hq : q ∈ band N) :
      (∑ D ∈ (companion q).divisors,
          if D.Coprime (companion q / D) then u D * (μ D : ℝ) * (f (companion q / D) : ℝ) else 0) =
        ∑ k ∈ Icc 1 (highKCap N),
          if k ∣ companion q then
            (if (companion q / k).Coprime k then
              (f k : ℝ) * (u (companion q / k) * (μ (companion q / k) : ℝ))
             else 0)
          else 0 := by
    have hp := (mem_filter.mp hq).2.pos
    have mp : 0 < companion q := by unfold companion; omega
    have mup : companion q < 2 * N := (companion_range hq).2
    let g (k : ℕ) : ℝ :=
      if (companion q / k).Coprime k then
        (f k : ℝ) * (u (companion q / k) * (μ (companion q / k) : ℝ))
      else 0
    have hbij : (∑ D ∈ (companion q).divisors,
          if D.Coprime (companion q / D) then u D * (μ D : ℝ) * (f (companion q / D) : ℝ) else 0) =
        ∑ k ∈ (companion q).divisors, g k := by
      rw [← Nat.sum_div_divisors (companion q) (fun k => g k)]
      apply sum_congr rfl
      intro D hd
      have hdv : D ∣ companion q := (Nat.mem_divisors.mp hd).1
      have hdiv_eq : companion q / (companion q / D) = D := Nat.div_div_self hdv mp.ne'
      unfold g
      rw [hdiv_eq]
      by_cases hco : D.Coprime (companion q / D)
      · rw [if_pos hco, if_pos hco]; ring
      · rw [if_neg hco, if_neg hco]
    rw [hbij, divisors_cut g mp mup.le]
    have hsub : Icc 1 (highKCap N) ⊆ Icc 1 (2 * N) := by
      apply Icc_subset_Icc_right
      unfold highKCap
      apply Nat.floor_le_of_le
      have hc1 : 1 ≤ ceilingD N := by
        unfold ceilingD
        exact one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) (by norm_num)
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact div_le_self (by positivity) hc1
    symm
    apply sum_subset hsub
    intro k hk hnk
    have hkm : k ∣ companion q →
        ((companion q / k : ℕ) : ℝ) ≤ ceilingD N := by
      intro hdv
      have hkgt : highKCap N < k := by
        have hk1 := (mem_Icc.mp hk).1
        exact lt_of_not_ge (fun hle => hnk (mem_Icc.mpr ⟨hk1, hle⟩))
      have hkreal : 2 * (N : ℝ) / ceilingD N < (k : ℝ) :=
        Nat.lt_of_floor_lt hkgt
      have hmul : (companion q / k : ℕ) * k = companion q := Nat.div_mul_cancel hdv
      have hle_m : ((companion q / k : ℕ) : ℝ) * (k : ℝ) ≤ 2 * (N : ℝ) := by
        rw [← Nat.cast_mul, hmul]
        exact_mod_cast mup.le
      have h1 : ((companion q / k : ℕ) : ℝ) * (2 * (N : ℝ) / ceilingD N) ≤
          ((companion q / k : ℕ) : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hkreal.le (Nat.cast_nonneg _)
      have h2 : ((companion q / k : ℕ) : ℝ) * (2 * (N : ℝ)) / ceilingD N ≤ 2 * (N : ℝ) := by
        have hstep := h1.trans hle_m
        rwa [mul_div_assoc'] at hstep
      have h2Npos : 0 < 2 * (N : ℝ) := by positivity
      rw [div_le_iff₀ hcp] at h2
      exact le_of_mul_le_mul_right (by linarith) h2Npos
    by_cases hdv : k ∣ companion q
    · rw [if_pos hdv]
      simp only [hsupp (companion q / k) (hkm hdv), zero_mul, mul_zero, ite_self]
    · rw [if_neg hdv]
  rw [sum_congr rfl hrow, sum_comm]
  apply sum_congr rfl
  intro k _
  rw [hits, sum_filter, mul_sum]
  apply sum_congr rfl
  intro q _
  by_cases hdv : k ∣ companion q
  · rw [if_pos hdv, if_pos hdv]
    by_cases hco : (companion q / k).Coprime k <;> simp [hco]
  · simp [hdv]

/-- Exact `k`-swapped identity for `roughTerm` when `u` is supported above `ceilingD N`. -/
theorem roughTerm_k_swap (s : Predicates) (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hsupp : ∀ D : ℕ, (D : ℝ) ≤ ceilingD N → u D = 0) :
    roughTerm s u N =
      - ∑ k ∈ Icc 1 (highKCap N),
          if IsRough (actualCut s N).U k then
            ∑ q ∈ hits N k,
              if (companion q / k).Coprime k then u (companion q / k) * (μ (companion q / k) : ℝ) else 0
          else 0 := by
  let f (k : ℕ) : ℤ := if IsRough (actualCut s N).U k then -1 else 0
  have h1 := row_k_swap u f hN hsupp
  have hlhs : roughTerm s u N =
      ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
        if D.Coprime (companion q / D) then u D * (μ D : ℝ) * (f (companion q / D) : ℝ) else 0 := by
    unfold roughTerm
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro D _
    unfold f
    by_cases hco : D.Coprime (companion q / D) <;>
      by_cases hro : IsRough (actualCut s N).U (companion q / D) <;>
      simp [hco, hro]
  rw [hlhs, h1, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  unfold f
  by_cases hro : IsRough (actualCut s N).U k <;> simp [hro]

/-- Exact `k`-swapped identity for `TypeI_high` under `shortSupport w`. -/
theorem typeI_high_k_swap_eventually (s : Predicates) {w : ℕ → ℕ → ℝ}
    (sup : shortSupport w) :
    ∀ᶠ N : ℕ in atTop,
      term (actualCut s) (high w) typeI N =
        ∑ k ∈ Icc 1 (highKCap N),
          (convPart (actualCut s N).U (smoothPart (actualCut s N).U k) : ℝ) *
            ∑ q ∈ hits N k,
              if (companion q / k).Coprime k then
                high w N (companion q / k) * (μ (companion q / k) : ℝ)
              else 0 := by
  filter_upwards [typeI_high_eq_convPart_eventually s sup, eventually_ge_atTop 1] with N heq hN
  rw [heq]
  have hsupp : ∀ D : ℕ, (D : ℝ) ≤ ceilingD N → high w N D = 0 := fun D hD =>
    if_neg (not_lt_of_ge hD)
  have hconv : term (actualCut s) (high w) convTypeI N =
      ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
        if D.Coprime (companion q / D) then
          high w N D * (μ D : ℝ) *
            (convPart (actualCut s N).U (smoothPart (actualCut s N).U (companion q / D)) : ℝ)
        else 0 := by
    unfold term applyRow convTypeI
    apply sum_congr rfl
    intro q hq
    have hp := (mem_filter.mp hq).2.pos
    have mp : 0 < companion q := by unfold companion; omega
    apply sum_congr rfl
    intro D hd
    have kp : 0 < companion q / D :=
      Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1) mp
    by_cases hco : D.Coprime (companion q / D)
    · rw [if_pos hco, if_pos hco, convPart_eq_convPart_smoothPart (actualCut s N).U kp]
    · simp [hco]
  rw [hconv]
  exact row_k_swap (high w N) (fun k => convPart (actualCut s N).U (smoothPart (actualCut s N).U k))
    hN hsupp

/-- Weighted `smoothCap` harmonic sum over odd integers `k ≤ 2N / D`, strictly sharper
than Scheme 19's `3 * (4 * log N)^4`. -/
def smoothColumnHarmonic (U N D : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (2 * N / D)).filter Odd, smoothCap U k

/-- Smooth harmonic tail over high divisors `D ∈ (ceilingD N, 2N]`. -/
def smoothHighSum (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ D ∈ Icc 1 (2 * N), |high w N D| * smoothColumnHarmonic (actualCut s N).U N D

/-- Odd-integer harmonic weight of `smoothCap U k` up to `2N / ceilingD N`. -/
def smoothHarmonicWeight (U N : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (highKCap N)).filter Odd, smoothCap U k / k

/-- Strengthened row bound using `smoothCap` instead of `3 * tau k ^ 2`. -/
theorem smooth_one_row (C : Cut) (u : ℕ → ℝ) (hq : q ∈ band N) :
    |applyRow u (convTypeI C) (companion q)| ≤
      ∑ D ∈ Icc 1 (2 * N), if D ∣ companion q then
        |u D| * smoothCap C.U (companion q / D) else 0 := by
  have hp := (mem_filter.mp hq).2.pos
  have mp : 0 < companion q := by unfold companion; omega
  rw [applyRow, divisors_cut _ mp (companion_range hq).2.le]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro D _
  by_cases dv : D ∣ companion q
  · rw [if_pos dv, if_pos dv]
    split
    · rw [abs_mul, abs_mul]
      have kp : 0 < companion q / D :=
        Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) mp
      apply mul_le_mul _ (convPart_abs_le_smoothCap C.U kp) (abs_nonneg _) (abs_nonneg _)
      exact mul_le_of_le_one_right (abs_nonneg _) (mu_bound D)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (smoothCap_nonneg _ _)
  · rw [if_neg dv, if_neg dv, abs_zero]

/-- Column injection from `hits N D` into odd integers in `[1, 2N / D]`. -/
theorem smooth_companion_column (U N : ℕ) {D : ℕ} (dp : 0 < D) :
    (∑ q ∈ hits N D, smoothCap U (companion q / D)) ≤ smoothColumnHarmonic U N D := by
  let f (q : ℕ) := companion q / D
  have inj : Set.InjOn f ↑(hits N D) := by
    intro q h r k eq
    have p := (mem_filter.mp (mem_filter.mp h).1).2.pos
    have t := (mem_filter.mp (mem_filter.mp k).1).2.pos
    have e := congrArg (D * ·) eq
    change D * (companion q / D) = D * (companion r / D) at e
    rw [Nat.mul_div_cancel' (mem_filter.mp h).2, Nat.mul_div_cancel' (mem_filter.mp k).2] at e
    unfold companion at e
    omega
  let S := (hits N D).image f
  have hsub : S ⊆ (Icc 1 (2 * N / D)).filter Odd := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨u, dv⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp u).2.pos
    have mpos : 0 < companion q := by unfold companion; omega
    have mup : companion q ≤ 2 * N := (companion_range u).2.le
    have modd : Odd (companion q) := ⟨q - 1, by unfold companion; omega⟩
    have xodd : Odd (companion q / D) :=
      Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr modd).of_dvd_left
        (Nat.div_dvd_of_dvd dv))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd mpos dv) dp,
      Nat.div_le_div_right mup⟩, xodd⟩
  rw [show (∑ q ∈ hits N D, smoothCap U (companion q / D)) = ∑ x ∈ S, smoothCap U x from
    (sum_image (f := smoothCap U) inj).symm]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => smoothCap_nonneg _ _)

/-- Exact improved column bound on `convTypeI`. -/
theorem smooth_convTypeI_bound (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) :
    |term (actualCut s) (high w) convTypeI N| ≤ smoothHighSum s w N := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun q hq => smooth_one_row (actualCut s N) (high w N) hq)).trans
  rw [sum_comm, smoothHighSum]
  apply sum_le_sum
  intro D hd
  have dp := (mem_Icc.mp hd).1
  rw [← sum_filter, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (smooth_companion_column (actualCut s N).U N dp) (abs_nonneg _)

/-- For `high w N D ≠ 0`, `smoothColumnHarmonic` is bounded by the odd `smoothCap` harmonic sum. -/
theorem smooth_column_le_harmonic (U : ℕ) {N D : ℕ} (hN : 1 ≤ N) (dp : 0 < D)
    (hhi : ceilingD N < (D : ℝ)) :
    smoothColumnHarmonic U N D ≤ 2 * (N : ℝ) / (D : ℝ) * smoothHarmonicWeight U N := by
  have hcp : 0 < ceilingD N := by unfold ceilingD; positivity
  have h2N_nn : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  have hsub : (Icc 1 (2 * N / D)).filter Odd ⊆ (Icc 1 (highKCap N)).filter Odd := by
    apply filter_subset_filter
    apply Icc_subset_Icc_right
    unfold highKCap
    apply Nat.le_floor
    have h1 : ((2 * N / D : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2 * N) D
    exact h1.trans (div_le_div_of_nonneg_left h2N_nn hcp hhi.le)
  unfold smoothColumnHarmonic smoothHarmonicWeight
  calc
    ∑ k ∈ (Icc 1 (2 * N / D)).filter Odd, smoothCap U k
        ≤ ∑ k ∈ (Icc 1 (2 * N / D)).filter Odd,
            2 * (N : ℝ) / (D : ℝ) * (smoothCap U k / (k : ℝ)) := by
          apply sum_le_sum
          intro k hk
          have hkr := mem_Icc.mp (mem_filter.mp hk).1
          have hkp : 0 < (k : ℝ) := by exact_mod_cast hkr.1
          have hkle : (k : ℝ) ≤ 2 * (N : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast ((Nat.le_div_iff_mul_le dp).mp hkr.2)
          calc
            smoothCap U k = (k : ℝ) * (smoothCap U k / (k : ℝ)) := by field_simp
            _ ≤ 2 * (N : ℝ) / (D : ℝ) * (smoothCap U k / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hkle
                (div_nonneg (smoothCap_nonneg _ _) hkp.le)
    _ ≤ 2 * (N : ℝ) / (D : ℝ) *
          ∑ k ∈ (Icc 1 (highKCap N)).filter Odd, smoothCap U k / (k : ℝ) := by
          rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro k _ _
          exact div_nonneg (smoothCap_nonneg _ _) (Nat.cast_nonneg _)

/-- Smooth harmonic bound: strictly sharper than `6 N (4 log N)^4 H_N`,
removing both the `3 * tau(k_r)^2` rough factor and the `(4 log N)^4` slack. -/
theorem smooth_harmonic_bound (s : Predicates) (w : ℕ → ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |term (actualCut s) (high w) convTypeI N| ≤
      2 * (N : ℝ) * smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N := by
  apply (smooth_convTypeI_bound s w N).trans
  rw [smoothHighSum, highHarmonic, mul_sum]
  apply sum_le_sum
  intro D hd
  have dp : 0 < D := (mem_Icc.mp hd).1
  by_cases hhi : ceilingD N < (D : ℝ)
  · apply (mul_le_mul_of_nonneg_left
      (smooth_column_le_harmonic (actualCut s N).U hN dp hhi) (abs_nonneg _)).trans
    exact le_of_eq (by ring)
  · have hzero : high w N D = 0 := if_neg hhi
    simp [hzero]

/-- Eventual smooth harmonic bound on `TypeI_high` for `shortSupport w`. -/
theorem smooth_harmonic_typeI_eventually (s : Predicates) {w : ℕ → ℕ → ℝ}
    (sup : shortSupport w) :
    ∀ᶠ N : ℕ in atTop,
      |term (actualCut s) (high w) typeI N| ≤
        2 * (N : ℝ) * smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N := by
  filter_upwards [typeI_high_eq_convPart_eventually s sup, eventually_ge_atTop 1] with N heq hN
  rw [heq]
  exact smooth_harmonic_bound s w hN

/-- Comparison with Scheme 19: `2 N * smoothHarmonicWeight * H_N ≤ 6 N (4 log N)^4 H_N`. -/
theorem smoothHarmonicWeight_le_s19 (U : ℕ) {N : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ log N) :
    smoothHarmonicWeight U N ≤ 3 * (4 * log N) ^ 4 := by
  have hsub : (Icc 1 (highKCap N)).filter Odd ⊆ Icc 1 (2 * N) := by
    apply (filter_subset _ _).trans
    apply Icc_subset_Icc_right
    unfold highKCap
    apply Nat.floor_le_of_le
    have hc1 : 1 ≤ ceilingD N := by
      unfold ceilingD
      exact one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) (by norm_num)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact div_le_self (by positivity) hc1
  have hg : log N ≤ log (↑(2 * N : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2 * N))
  have lg : 2 * log (↑(2 * N : ℕ) : ℝ) ≤ 4 * log N := by
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hm := harmonic_bound 2 (show 0 < 2 * N by omega) (hl.trans hg)
  unfold smoothHarmonicWeight
  calc
    ∑ k ∈ (Icc 1 (highKCap N)).filter Odd, smoothCap U k / (k : ℝ)
        ≤ ∑ k ∈ (Icc 1 (highKCap N)).filter Odd, 3 * (tau k ^ 2 / (k : ℝ)) := by
          apply sum_le_sum
          intro k hk
          have hkp : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (smoothCap_le_three_tau_sq U hkp) (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Icc 1 (2 * N), 3 * (tau k ^ 2 / (k : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro k _ _
          unfold tau; positivity
    _ = 3 * ∑ k ∈ Icc 1 (2 * N), tau k ^ 2 / (k : ℝ) := by rw [← mul_sum]
    _ ≤ 3 * (4 * log N) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hm.trans (pow_le_pow_left₀ (by linarith) lg 4)

/-- Smooth-weighted tail condition, strictly weaker than `lightTail`. -/
def smoothLightTail (s : Predicates) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
    smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N * log N ^ B ≤ 1

/-- Any `lightTail` implies `smoothLightTail` (with 5 extra log powers absorbed). -/
theorem smoothLightTail_of_lightTail (s : Predicates) {w : ℕ → ℕ → ℝ} (ht : lightTail w) :
    smoothLightTail s w := by
  intro B
  filter_upwards [ht (B + 5), eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 768]
    with N h hN hl
  change 768 ≤ log N at hl
  have hl1 : 1 ≤ log N := by linarith
  have hwt := smoothHarmonicWeight_le_s19 (actualCut s N).U hN hl1
  have hlog_pos : 0 < log N := by linarith
  have hhn_nn : 0 ≤ highHarmonic w N :=
    sum_nonneg fun D _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have h3 : 3 * (4 * log N) ^ 4 ≤ log N ^ 5 := by
    calc
      3 * (4 * log N) ^ 4 = 768 * log N ^ 4 := by ring
      _ ≤ log N * log N ^ 4 := mul_le_mul_of_nonneg_right hl (pow_nonneg hlog_pos.le 4)
      _ = log N ^ 5 := by ring
  calc
    smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N * log N ^ B
        ≤ log N ^ 5 * highHarmonic w N * log N ^ B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hwt.trans h3) hhn_nn) (pow_nonneg hlog_pos.le B)
    _ = highHarmonic w N * log N ^ (B + 5) := by rw [pow_add]; ring
    _ ≤ 1 := h

/-- Negligibility of `TypeI_high` under `shortSupport` and `smoothLightTail`. -/
theorem typeI_from_smooth_harmonic (s : Predicates) {w : ℕ → ℕ → ℝ}
    (sup : shortSupport w) (tail : smoothLightTail s w) :
    negligible (term (actualCut s) (high w) typeI) := by
  intro B c cp
  filter_upwards [smooth_harmonic_typeI_eventually s sup, tail (B + 1),
    eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 1 (2 / c))]
    with N hbd htail hN hlog
  change max 1 (2 / c) ≤ log N at hlog
  have hl1 : 1 ≤ log N := le_trans (le_max_left _ _) hlog
  have h2c : 2 / c ≤ log N := le_trans (le_max_right _ _) hlog
  have hlp : 0 < log N := by linarith
  have hstep := mul_le_mul_of_nonneg_right hbd (pow_nonneg hlp.le B)
  have hmul : 2 * (N : ℝ) * (smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N *
      log N ^ (B + 1)) ≤ 2 * (N : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * (N : ℝ) by positivity)
  have hdiv : 2 * (N : ℝ) ≤ c * (N : ℝ) * log N := by
    have : 2 ≤ c * log N := by rw [div_le_iff₀ cp] at h2c; linarith
    nlinarith [show (0 : ℝ) ≤ N by positivity]
  have hkey : |term (actualCut s) (high w) typeI N| * log N ^ B * log N ≤
      c * (N : ℝ) * log N := by
    calc
      |term (actualCut s) (high w) typeI N| * log N ^ B * log N
          ≤ (2 * (N : ℝ) * smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N) *
              log N ^ B * log N := mul_le_mul_of_nonneg_right hstep hlp.le
      _ = 2 * (N : ℝ) * (smoothHarmonicWeight (actualCut s N).U N * highHarmonic w N *
              log N ^ (B + 1)) := by rw [pow_succ]; ring
      _ ≤ 2 * (N : ℝ) := hmul
      _ ≤ c * (N : ℝ) * log N := hdiv
  exact le_of_mul_le_mul_right hkey hlp

/-- Conditional finiteness via the tightened `smoothCap` harmonic criterion. -/
theorem smooth_harmonic_prime_finiteness {s : Predicates} {K : ℕ} {w : ℕ → ℕ → ℝ}
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (tail : smoothLightTail s w) (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  smoothed_suboctave_finiteness
    (excision_from_high b ma (typeI_from_smooth_harmonic s sup tail) sh) g

/-- Conditional finiteness from separate control of the `U`-rough and non-`U`-rough sums. -/
theorem split_high_prime_finiteness {s : Predicates} {K : ℕ} {w : ℕ → ℕ → ℝ}
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (hrough : negligible (fun N => roughTerm s (high w N) N))
    (hnonrough : negligible (fun N => nonRoughTerm s (high w N) N))
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hhigh : negligible (term (actualCut s) (high w) typeI) :=
    actual_negligible_of_agree (negligible_add hrough hnonrough)
      (typeI_high_rough_split_eventually s sup)
  exact smoothed_suboctave_finiteness (excision_from_high b ma hhigh sh) g

/-- Conditional finiteness from separate control of the 3-way split:
`U`-rough, `1 < smoothPart ≤ U`, and `U < smoothPart`. -/
theorem three_split_high_prime_finiteness {s : Predicates} {K : ℕ} {w : ℕ → ℕ → ℝ}
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (hrough : negligible (fun N => roughTerm s (high w N) N))
    (hsmall : negligible (fun N => smoothSmallTerm s (high w N) N))
    (hlarge : negligible (fun N => smoothLargeTerm s (high w N) N))
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hhigh : negligible (term (actualCut s) (high w) typeI) :=
    actual_negligible_of_agree (negligible_add (negligible_add hrough hsmall) hlarge)
      (typeI_high_three_split_eventually s sup)
  exact smoothed_suboctave_finiteness (excision_from_high b ma hhigh sh) g

/-- Negligibility of a finite sum of negligible sequences. -/
theorem negligible_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ I, negligible (f i)) :
    negligible (fun N => ∑ i ∈ I, f i N) := by
  induction I using Finset.induction_on with
  | empty =>
    intro B c cp
    exact Eventually.of_forall fun N => by
      simp only [sum_empty, abs_zero, zero_mul]
      exact mul_nonneg cp.le (Nat.cast_nonneg N)
  | @insert a I ha ih =>
    have h1 := hf a (mem_insert_self a I)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    apply actual_negligible_of_agree (negligible_add h1 h2)
    exact Eventually.of_forall fun N => by rw [sum_insert ha]

/-- Linearity of `term` in the sieve weight `w`. -/
theorem term_finset_sum {ι : Type*} (I : Finset ι) (C : ℕ → Cut)
    (v : ι → ℕ → ℕ → ℝ) (F : Cut → ℕ → ℕ → ℤ) (N : ℕ) :
    term C (fun N D => ∑ i ∈ I, v i N D) F N = ∑ i ∈ I, term C (v i) F N := by
  unfold term applyRow
  calc
    ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
        (if D.Coprime (companion q / D) then
          (∑ i ∈ I, v i N D) * (μ D : ℝ) * (F (C N) D (companion q / D) : ℝ)
         else 0)
        = ∑ q ∈ band N, ∑ D ∈ (companion q).divisors, ∑ i ∈ I,
            (if D.Coprime (companion q / D) then
              v i N D * (μ D : ℝ) * (F (C N) D (companion q / D) : ℝ)
             else 0) := by
          apply sum_congr rfl; intro q _
          apply sum_congr rfl; intro D _
          by_cases hco : D.Coprime (companion q / D)
          · simp [sum_mul]
          · simp [hco]
    _ = ∑ i ∈ I, ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
          (if D.Coprime (companion q / D) then
            v i N D * (μ D : ℝ) * (F (C N) D (companion q / D) : ℝ)
           else 0) := by
          rw [sum_comm]
          apply sum_congr rfl; intro q _
          exact sum_comm

/-- Banded / bilinear conditional finiteness bridge: if `high w` splits into finitely many
sub-weights (e.g. dyadic bands or well-factorable pieces) each having negligible `convTypeI`
contribution, then `Excision` and suboctave finiteness follow. -/
theorem bilinear_high_prime_finiteness {s : Predicates} {K : ℕ} {w : ℕ → ℕ → ℝ}
    {ι : Type*} (I : Finset ι) (pieces : ι → ℕ → ℕ → ℝ)
    (hdecomp : ∀ᶠ N : ℕ in atTop, ∀ D ∈ Icc 1 (2 * N), high w N D = ∑ i ∈ I, pieces i N D)
    (hneg : ∀ i ∈ I, negligible (term (actualCut s) (pieces i) convTypeI))
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hsum : negligible (fun N => ∑ i ∈ I, term (actualCut s) (pieces i) convTypeI N) :=
    negligible_finset_sum I _ hneg
  have heq : ∀ᶠ N : ℕ in atTop,
      term (actualCut s) (high w) typeI N =
        ∑ i ∈ I, term (actualCut s) (pieces i) convTypeI N := by
    filter_upwards [typeI_high_eq_convPart_eventually s sup, hdecomp] with N h1 h2
    rw [h1, ← term_finset_sum]
    unfold term applyRow
    apply sum_congr rfl
    intro q hq
    have hp := (mem_filter.mp hq).2.pos
    have mp : 0 < companion q := by unfold companion; omega
    have mup : companion q ≤ 2 * N := (companion_range hq).2.le
    apply sum_congr rfl
    intro D hd
    have hD : D ∈ Icc 1 (2 * N) :=
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 mp,
        (Nat.le_of_dvd mp (Nat.mem_divisors.mp hd).1).trans mup⟩
    rw [h2 D hD]
  exact smoothed_suboctave_finiteness
    (excision_from_high b ma (actual_negligible_of_agree hsum heq) sh) g

end
end Erdos287PrimeTheory.Scheme22HighTypeI

