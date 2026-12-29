import Erdos287PrimeTheory.Scheme22HighTypeI
import Erdos287.Scheme9Factor
import Erdos287.EbadiDivFactor

/-!
# Round 6 Path B: Well-Factorable Bridge, Tighter `convPart` Bounds, and `η`-Parameterization

This module extends `Erdos287PrimeTheory.Scheme22HighTypeI` with:
1. Tighter `convPart` bounds: `3 ^ ω(k_s)` when `smoothPart U k` is squarefree,
   `omegaWeight (smoothPart U k) ≤ 4 ^ ω(k_s)` for all positive `k`, the exact
   square identity showing why `Squarefree (smoothPart U k)` is sharp, the
   Euler product upper bound, and the exact constant-1 harmonic bound
   `∑_{k=1}^K |convPart U k| / k ≤ (1 + log U)^2 (1 + log K)` saving a full
   `log N` factor over `τ(k_s)^2`.
2. Quantitative `e > (log N)^{B'}` tail truncation via `1 / e^2` and `τ(e)^K ≤ e^{1/2}`.
3. `η`-parameterization of the low Type I level `0.4994 → 1/2 - δ` using only
   the existing `Erdos287GapTheory.primeCountingBV` predicate, plus the exact
   finite-scale degeneracy threshold `N < 2^{1/η - 1}` for `cutUEta η N = 1`.
4. Well-factorable weights reusing `Erdos287.Scheme9` and `Erdos287.EbadiDiv`,
   the exact all-`n` Möbius-inversion identity `wellFactorable_mul_moebius`,
   explicit `ShiftedPrimeWFLevel` and `HighMainTermNegligible` predicates
   (with zero new postulates), and conditional bridge theorems into
   `excision_from_high` and `smoothed_suboctave_finiteness`.
-/

namespace Erdos287PrimeTheory.Scheme23WellFactorable
open Finset Filter Real
open Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open Erdos287PrimeTheory.Scheme19Actual Erdos287PrimeTheory.Scheme22HighTypeI
open Erdos287PrimeTheory.Chen
open Erdos287
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1700000

/-! ## Section 1: Tighter `convPart` bounds and constant-1 harmonic `log` saving -/

/-- Exact prime-power cap `∏_{p ∣ n} (if v_p(n) = 1 then 3 else 4)`. -/
def omegaWeight (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, if n.factorization p = 1 then (3 : ℝ) else 4

/-- Tightened local cap using `omegaWeight` instead of `tau ^ 2`. -/
def smoothCapOmega (U k : ℕ) : ℝ :=
  if smoothPart U k ≤ U then 1 else omegaWeight (smoothPart U k)

/-- Odd-integer harmonic weight of `smoothCapOmega U k` up to `highKCap N`. -/
def smoothHarmonicOmegaWeight (U N : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (highKCap N)).filter Odd, smoothCapOmega U k / (k : ℝ)

/-- Cubefree divisor weight `2^{ω_1(a)}` for cubefree `a`, and `0` otherwise. -/
def cubefreeTwoOmega (a : ℕ) : ℝ :=
  if ∀ p ∈ a.primeFactors, a.factorization p ≤ 2 then
    (2 : ℝ) ^ (a.primeFactors.filter fun p => a.factorization p = 1).card
  else 0

/-- Multiplicative Euler factor upper bound for `omegaWeight (smoothPart U k)`. -/
def eulerFactorU (U p : ℕ) : ℝ :=
  if p ≤ U then 1 + 3 / (p : ℝ) + 4 / ((p : ℝ) * ((p : ℝ) - 1))
  else 1 + 1 / ((p : ℝ) - 1)

theorem omegaWeight_nonneg (n : ℕ) : 0 ≤ omegaWeight n := by
  unfold omegaWeight
  apply prod_nonneg
  intro p _
  split_ifs <;> norm_num

theorem omegaWeight_one : omegaWeight 1 = 1 := by
  unfold omegaWeight
  simp

theorem omegaWeight_eq_three_omega_of_squarefree {n : ℕ} (hn : Squarefree n) :
    omegaWeight n = (3 : ℝ) ^ n.primeFactors.card := by
  unfold omegaWeight
  calc
    ∏ p ∈ n.primeFactors, (if n.factorization p = 1 then (3 : ℝ) else 4)
        = ∏ _p ∈ n.primeFactors, (3 : ℝ) := by
          apply prod_congr rfl
          intro p hp
          have hmem := Nat.mem_primeFactors.mp hp
          rw [if_pos (Nat.factorization_eq_one_of_squarefree hn hmem.1 hmem.2.1)]
    _ = (3 : ℝ) ^ n.primeFactors.card := by rw [prod_const]

theorem omegaWeight_le_four_omega (n : ℕ) :
    omegaWeight n ≤ (4 : ℝ) ^ n.primeFactors.card := by
  unfold omegaWeight
  calc
    ∏ p ∈ n.primeFactors, (if n.factorization p = 1 then (3 : ℝ) else 4)
        ≤ ∏ _p ∈ n.primeFactors, (4 : ℝ) := by
          apply Finset.prod_le_prod
          · intro p _; split_ifs <;> norm_num
          · intro p _; split_ifs <;> norm_num
    _ = (4 : ℝ) ^ n.primeFactors.card := by rw [prod_const]

theorem tau_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    tau n = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
  unfold tau
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  apply prod_congr rfl
  intro p _
  push_cast
  rfl

theorem omegaWeight_le_tau_sq {n : ℕ} (hn : 0 < n) : omegaWeight n ≤ tau n ^ 2 := by
  unfold omegaWeight
  rw [tau_eq_prod_primeFactors hn, ← prod_pow]
  apply Finset.prod_le_prod
  · intro p _; split_ifs <;> norm_num
  · intro p hp
    have hpos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]; exact hp))
    split_ifs with h1
    · rw [h1]; norm_num
    · have h2 : (2 : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast (show 2 ≤ n.factorization p by omega)
      nlinarith

theorem smoothCapOmega_nonneg (U k : ℕ) : 0 ≤ smoothCapOmega U k := by
  unfold smoothCapOmega
  split_ifs
  · norm_num
  · exact omegaWeight_nonneg _

theorem smoothCapOmega_le_smoothCap (U k : ℕ) :
    smoothCapOmega U k ≤ smoothCap U k := by
  unfold smoothCapOmega smoothCap
  split_ifs
  · exact le_rfl
  · exact omegaWeight_le_tau_sq (smoothPart_pos U k)

theorem smoothHarmonicOmegaWeight_le_smooth (U N : ℕ) :
    smoothHarmonicOmegaWeight U N ≤ smoothHarmonicWeight U N := by
  unfold smoothHarmonicOmegaWeight smoothHarmonicWeight
  apply sum_le_sum
  intro k _
  exact div_le_div_of_nonneg_right (smoothCapOmega_le_smoothCap U k) (Nat.cast_nonneg _)

/-- Every nonzero term of `smallMu U * smallMu U` at `a` comes from a pair of
squarefree divisors `x1, x2` with `x1 * x2 = a`, so `a` is cubefree and has at
most `2^{ω_1(a)}` contributing pairs. -/
theorem smallMu_sq_abs_le_cubefreeTwoOmega (U a : ℕ) :
    |(((smallMu U * smallMu U) a : ℤ) : ℝ)| ≤ cubefreeTwoOmega a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [cubefreeTwoOmega]
  rw [mul_apply, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  let S := a.divisorsAntidiagonal.filter fun x => Squarefree x.1 ∧ Squarefree x.2
  have h1 : (∑ x ∈ a.divisorsAntidiagonal,
        |((smallMu U x.1 * smallMu U x.2 : ℤ) : ℝ)|) ≤
      ∑ _x ∈ S, (1 : ℝ) := by
    calc
      ∑ x ∈ a.divisorsAntidiagonal, |((smallMu U x.1 * smallMu U x.2 : ℤ) : ℝ)|
          = ∑ x ∈ S, |((smallMu U x.1 * smallMu U x.2 : ℤ) : ℝ)| := by
            symm
            apply sum_subset (filter_subset _ _)
            intro x hx hnx
            have hns : ¬(Squarefree x.1 ∧ Squarefree x.2) := fun hs =>
              hnx (mem_filter.mpr ⟨hx, hs⟩)
            by_cases hsq1 : Squarefree x.1
            · have hns2 : ¬Squarefree x.2 := fun h2 => hns ⟨hsq1, h2⟩
              have hm2 : smallMu U x.2 = 0 := by
                change (if x.2 ≤ U then μ x.2 else 0) = 0
                split_ifs
                · exact moebius_eq_zero_of_not_squarefree hns2
                · rfl
              simp [hm2]
            · have hm1 : smallMu U x.1 = 0 := by
                change (if x.1 ≤ U then μ x.1 else 0) = 0
                split_ifs
                · exact moebius_eq_zero_of_not_squarefree hsq1
                · rfl
              simp [hm1]
      _ ≤ ∑ _x ∈ S, (1 : ℝ) := by
            apply sum_le_sum
            intro x _
            rw [Int.cast_mul, abs_mul]
            have hm1 : |(smallMu U x.1 : ℝ)| ≤ 1 := by
              change |((if x.1 ≤ U then μ x.1 else 0 : ℤ) : ℝ)| ≤ 1
              split_ifs
              · exact mu_bound x.1
              · norm_num
            have hm2 : |(smallMu U x.2 : ℝ)| ≤ 1 := by
              change |((if x.2 ≤ U then μ x.2 else 0 : ℤ) : ℝ)| ≤ 1
              split_ifs
              · exact mu_bound x.2
              · norm_num
            exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hm2
  apply h1.trans
  unfold cubefreeTwoOmega
  split_ifs with hcf
  · let P1 := a.primeFactors.filter fun p => a.factorization p = 1
    let φ (x : ℕ × ℕ) : Finset ℕ := x.1.primeFactors.filter fun p => a.factorization p = 1
    have hmap : ∀ x ∈ S, φ x ∈ P1.powerset := by
      intro x hx
      have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hx).1).1
      rw [mem_powerset]
      intro p hp
      have hm := mem_filter.mp hp
      have hpd : p ∣ a := (Nat.dvd_of_mem_primeFactors hm.1).trans ⟨x.2, hmul.symm⟩
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hm.1, hpd, ha0⟩, hm.2⟩
    have hinj : Set.InjOn φ ↑S := by
      intro x hx y hy hxy
      have hxmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hx).1).1
      have hymul : y.1 * y.2 = a := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hy).1).1
      have hxsq := (mem_filter.mp hx).2
      have hysq := (mem_filter.mp hy).2
      have hx1p : x.1 ≠ 0 := (mul_ne_zero_iff.mp (hxmul.symm ▸ ha0)).1
      have hx2p : x.2 ≠ 0 := (mul_ne_zero_iff.mp (hxmul.symm ▸ ha0)).2
      have hy1p : y.1 ≠ 0 := (mul_ne_zero_iff.mp (hymul.symm ▸ ha0)).1
      have hy2p : y.2 ≠ 0 := (mul_ne_zero_iff.mp (hymul.symm ▸ ha0)).2
      have h1eq : x.1 = y.1 := by
        apply Nat.eq_of_factorization_eq hx1p hy1p
        intro p
        by_cases hp : p.Prime
        · have hvx : x.1.factorization p + x.2.factorization p = a.factorization p := by
            rw [← hxmul, Nat.factorization_mul hx1p hx2p]; rfl
          have hvy : y.1.factorization p + y.2.factorization p = a.factorization p := by
            rw [← hymul, Nat.factorization_mul hy1p hy2p]; rfl
          have hx1b : x.1.factorization p ≤ 1 := by
            by_cases hd : p ∣ x.1
            · exact (Nat.factorization_eq_one_of_squarefree hxsq.1 hp hd).le
            · simp [Nat.factorization_eq_zero_of_not_dvd hd]
          have hx2b : x.2.factorization p ≤ 1 := by
            by_cases hd : p ∣ x.2
            · exact (Nat.factorization_eq_one_of_squarefree hxsq.2 hp hd).le
            · simp [Nat.factorization_eq_zero_of_not_dvd hd]
          have hy1b : y.1.factorization p ≤ 1 := by
            by_cases hd : p ∣ y.1
            · exact (Nat.factorization_eq_one_of_squarefree hysq.1 hp hd).le
            · simp [Nat.factorization_eq_zero_of_not_dvd hd]
          have hy2b : y.2.factorization p ≤ 1 := by
            by_cases hd : p ∣ y.2
            · exact (Nat.factorization_eq_one_of_squarefree hysq.2 hp hd).le
            · simp [Nat.factorization_eq_zero_of_not_dvd hd]
          by_cases hpa : p ∣ a
          · have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
            have hle2 := hcf p hmem
            by_cases ha1 : a.factorization p = 1
            · have hiff : p ∈ φ x ↔ p ∈ φ y := by rw [hxy]
              have hpx : p ∈ φ x ↔ p ∣ x.1 := by
                simp [φ, ha1, Nat.mem_primeFactors, hp, hx1p]
              have hpy : p ∈ φ y ↔ p ∣ y.1 := by
                simp [φ, ha1, Nat.mem_primeFactors, hp, hy1p]
              have hd_iff : p ∣ x.1 ↔ p ∣ y.1 := hpx.symm.trans (hiff.trans hpy)
              by_cases hdx : p ∣ x.1
              · rw [Nat.factorization_eq_one_of_squarefree hxsq.1 hp hdx,
                    Nat.factorization_eq_one_of_squarefree hysq.1 hp (hd_iff.mp hdx)]
              · rw [Nat.factorization_eq_zero_of_not_dvd hdx,
                    Nat.factorization_eq_zero_of_not_dvd (fun h => hdx (hd_iff.mpr h))]
            · have hpos_a : 0 < a.factorization p :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
                  rw [Nat.support_factorization]; exact hmem))
              omega
          · have hza : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
            omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      have h2eq : x.2 = y.2 := by
        have h : y.1 * x.2 = y.1 * y.2 := by rw [← h1eq, hxmul]; rw [← hymul, ← h1eq]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hy1p) h
      exact Prod.ext h1eq h2eq
    have hcard : S.card ≤ P1.powerset.card :=
      card_le_card_of_injOn φ (fun x hx => hmap x hx) hinj
    rw [card_powerset] at hcard
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  · have hempty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hcf
      intro p hp
      have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hx).1).1
      have hxsq := (mem_filter.mp hx).2
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hx1p : x.1 ≠ 0 := (mul_ne_zero_iff.mp (hmul.symm ▸ ha0)).1
      have hx2p : x.2 ≠ 0 := (mul_ne_zero_iff.mp (hmul.symm ▸ ha0)).2
      rw [← hmul, Nat.factorization_mul hx1p hx2p]
      change x.1.factorization p + x.2.factorization p ≤ 2
      have h1b : x.1.factorization p ≤ 1 := by
        by_cases hd : p ∣ x.1
        · exact (Nat.factorization_eq_one_of_squarefree hxsq.1 hpp hd).le
        · simp [Nat.factorization_eq_zero_of_not_dvd hd]
      have h2b : x.2.factorization p ≤ 1 := by
        by_cases hd : p ∣ x.2
        · exact (Nat.factorization_eq_one_of_squarefree hxsq.2 hpp hd).le
        · simp [Nat.factorization_eq_zero_of_not_dvd hd]
      omega
    rw [hempty, sum_empty]

theorem cubefreeTwoOmega_mul_of_coprime {a b : ℕ} (hco : a.Coprime b) :
    cubefreeTwoOmega (a * b) = cubefreeTwoOmega a * cubefreeTwoOmega b := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, Nat.coprime_zero_left] at hco ⊢; subst hco; simp [cubefreeTwoOmega]
  by_cases hb : b = 0
  · subst hb; simp only [mul_zero, Nat.coprime_zero_right] at hco ⊢; subst hco; simp [cubefreeTwoOmega]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpp := Nat.prime_of_mem_primeFactors hpa
    exact hpp.not_dvd_one (hco.gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have hfac_a : ∀ p ∈ a.primeFactors, (a * b).factorization p = a.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha hb]
    have hnot : ¬p ∣ b := fun hd =>
      (Finset.disjoint_left.mp hdisj hp) (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnot]
  have hfac_b : ∀ p ∈ b.primeFactors, (a * b).factorization p = b.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha hb]
    have hnot : ¬p ∣ a := fun hd =>
      (Finset.disjoint_right.mp hdisj hp) (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnot]
  have hcf_iff : (∀ p ∈ (a * b).primeFactors, (a * b).factorization p ≤ 2) ↔
      (∀ p ∈ a.primeFactors, a.factorization p ≤ 2) ∧
      (∀ p ∈ b.primeFactors, b.factorization p ≤ 2) := by
    rw [hpf]
    constructor
    · intro h
      exact ⟨fun p hp => by rw [← hfac_a p hp]; exact h p (mem_union_left _ hp),
             fun p hp => by rw [← hfac_b p hp]; exact h p (mem_union_right _ hp)⟩
    · rintro ⟨ha2, hb2⟩ p hp
      rcases mem_union.mp hp with hpa | hpb
      · rw [hfac_a p hpa]; exact ha2 p hpa
      · rw [hfac_b p hpb]; exact hb2 p hpb
  unfold cubefreeTwoOmega
  have hite : (if ∀ p ∈ (a * b).primeFactors, (a * b).factorization p ≤ 2 then
      (2 : ℝ) ^ ((a * b).primeFactors.filter fun p => (a * b).factorization p = 1).card
    else 0) =
    if (∀ p ∈ a.primeFactors, a.factorization p ≤ 2) ∧
       (∀ p ∈ b.primeFactors, b.factorization p ≤ 2) then
      (2 : ℝ) ^ ((a * b).primeFactors.filter fun p => (a * b).factorization p = 1).card
    else 0 := by
    by_cases h1 : ∀ p ∈ (a * b).primeFactors, (a * b).factorization p ≤ 2
    · rw [if_pos h1, if_pos (hcf_iff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hcf_iff.mpr h2))]
  rw [hite]
  by_cases hca : ∀ p ∈ a.primeFactors, a.factorization p ≤ 2
  · by_cases hcb : ∀ p ∈ b.primeFactors, b.factorization p ≤ 2
    · rw [if_pos ⟨hca, hcb⟩, if_pos hca, if_pos hcb, ← pow_add]
      congr 1
      have hfilt_eq : ((a * b).primeFactors.filter fun p => (a * b).factorization p = 1) =
          (a.primeFactors.filter fun p => a.factorization p = 1) ∪
          (b.primeFactors.filter fun p => b.factorization p = 1) := by
        ext p
        rw [hpf]
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hpa | hpb, hf⟩
          · left; exact ⟨hpa, by rwa [← hfac_a p hpa]⟩
          · right; exact ⟨hpb, by rwa [← hfac_b p hpb]⟩
        · rintro (⟨hpa, hf⟩ | ⟨hpb, hf⟩)
          · exact ⟨Or.inl hpa, by rwa [hfac_a p hpa]⟩
          · exact ⟨Or.inr hpb, by rwa [hfac_b p hpb]⟩
      rw [hfilt_eq, card_union_of_disjoint]
      exact hdisj.mono (filter_subset _ _) (filter_subset _ _)
    · rw [if_neg (fun h => hcb h.2), if_pos hca, if_neg hcb, mul_zero]
  · rw [if_neg (fun h => hca h.1), if_neg hca, zero_mul]

theorem cubefreeTwoOmega_prime_pow {p j : ℕ} (hp : p.Prime) :
    cubefreeTwoOmega (p ^ j) =
      if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 1 else 0 := by
  by_cases h0 : j = 0
  · subst h0
    unfold cubefreeTwoOmega
    simp
  have hpf : (p ^ j).primeFactors = {p} := Nat.primeFactors_prime_pow h0 hp
  have hfac : (p ^ j).factorization p = j := by simp [hp.factorization_pow]
  unfold cubefreeTwoOmega
  rw [hpf]
  by_cases h1 : j = 1
  · subst h1
    have hfp : p.factorization p = 1 := hp.factorization_self
    have hcond : ∀ q ∈ ({p} : Finset ℕ), p.factorization q ≤ 2 := by
      intro q hq; rw [mem_singleton.mp hq, hfp]; decide
    have hcard : ({p} : Finset ℕ).filter (fun q => p.factorization q = 1) = {p} := by
      apply filter_true_of_mem; intro q hq; rw [mem_singleton.mp hq, hfp]
    rw [pow_one, if_pos hcond, hcard, card_singleton, pow_one]
    norm_num
  · by_cases h2 : j = 2
    · subst h2
      have hfp : (p ^ 2).factorization p = 2 := by simp [hp.factorization_pow]
      have hcond : ∀ q ∈ ({p} : Finset ℕ), (p ^ 2).factorization q ≤ 2 := by
        intro q hq; rw [mem_singleton.mp hq, hfp]
      have hcard : ({p} : Finset ℕ).filter (fun q => (p ^ 2).factorization q = 1) = ∅ := by
        apply filter_false_of_mem; intro q hq; rw [mem_singleton.mp hq, hfp]; decide
      rw [if_pos hcond, hcard, card_empty, pow_zero]
      norm_num
    · have hgt : ¬(j ≤ 2) := by omega
      have hfp : (p ^ j).factorization p = j := by simp [hp.factorization_pow]
      have hcond : ¬(∀ q ∈ ({p} : Finset ℕ), (p ^ j).factorization q ≤ 2) := fun hc =>
        hgt (by have h := hc p (mem_singleton_self p); rwa [hfp] at h)
      rw [if_neg hcond, if_neg h0, if_neg h1, if_neg h2]

theorem sum_cubefreeTwoOmega_prime_pow {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    (∑ a ∈ (p ^ j).divisors, cubefreeTwoOmega a) = if j = 1 then 3 else 4 := by
  rw [Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  calc
    ∑ i ∈ range (j + 1), cubefreeTwoOmega (p ^ i)
        = ∑ i ∈ range (j + 1),
            (if i = 0 then (1 : ℝ) else if i = 1 then 2 else if i = 2 then 1 else 0) := by
          apply sum_congr rfl
          intro i _
          exact cubefreeTwoOmega_prime_pow hp
    _ = if j = 1 then 3 else 4 := by
          by_cases h1 : j = 1
          · subst h1; norm_num [sum_range_succ]
          · have hsub : range 3 ⊆ range (j + 1) := range_mono (by omega)
            rw [← sum_subset hsub]
            · norm_num [sum_range_succ, h1]
            · intro i hi hni
              have hi_lt : i < j + 1 := mem_range.mp hi
              have hi_ge : 3 ≤ i := by
                by_contra hlt
                exact hni (mem_range.mpr (by omega))
              simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

theorem sum_cubefreeTwoOmega_eq_omegaWeight {s : ℕ} (hs : 0 < s) :
    (∑ a ∈ s.divisors, cubefreeTwoOmega a) = omegaWeight s := by
  have hmul : ∀ m n : ℕ, m.Coprime n →
      (∑ a ∈ (m * n).divisors, cubefreeTwoOmega a) =
        (∑ a ∈ m.divisors, cubefreeTwoOmega a) *
        (∑ b ∈ n.divisors, cubefreeTwoOmega b) := by
    intro m n hco
    rw [Nat.divisors_mul, sum_mul_sum, ← sum_product']
    refine (sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_mul]
      exact ⟨x.1, (mem_product.mp hx).1, x.2, (mem_product.mp hx).2, rfl⟩
    · intro x hx y hy heq
      have hx1 : x.1 ∣ m := (Nat.mem_divisors.mp (mem_product.mp hx).1).1
      have hx2 : x.2 ∣ n := (Nat.mem_divisors.mp (mem_product.mp hx).2).1
      have hy1 : y.1 ∣ m := (Nat.mem_divisors.mp (mem_product.mp hy).1).1
      have hy2 : y.2 ∣ n := (Nat.mem_divisors.mp (mem_product.mp hy).2).1
      have h1d : x.1 ∣ y.1 :=
        ((hco.coprime_dvd_left hx1).coprime_dvd_right hy2).dvd_of_dvd_mul_right ⟨x.2, heq.symm⟩
      have h2d : y.1 ∣ x.1 :=
        ((hco.coprime_dvd_left hy1).coprime_dvd_right hx2).dvd_of_dvd_mul_right ⟨y.2, heq⟩
      have h1e : x.1 = y.1 := Nat.dvd_antisymm h1d h2d
      have hxp : 0 < x.1 := Nat.pos_of_ne_zero (by
        intro z; exact (Nat.mem_divisors.mp (mem_product.mp hx).1).2 (zero_dvd_iff.mp (z ▸ hx1)))
      have h2e : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hxp (by rw [← h1e] at heq; exact heq)
      exact Prod.ext h1e h2e
    · intro c hc
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hc
      exact ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro x hx
      have hx1 : x.1 ∣ m := (Nat.mem_divisors.mp (mem_product.mp hx).1).1
      have hx2 : x.2 ∣ n := (Nat.mem_divisors.mp (mem_product.mp hx).2).1
      exact (cubefreeTwoOmega_mul_of_coprime
        ((hco.coprime_dvd_left hx1).coprime_dvd_right hx2)).symm
  let f (n : ℕ) : ℝ := ∑ a ∈ n.divisors, cubefreeTwoOmega a
  have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ s.primeFactors) →
      f (∏ p ∈ S, p ^ s.factorization p) =
        ∏ p ∈ S, if s.factorization p = 1 then (3 : ℝ) else 4 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [f, cubefreeTwoOmega]
    | @insert p S hp ih =>
      intro hpr
      have hp_mem : p ∈ s.primeFactors := hpr p (mem_insert_self p S)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hS : ∀ q ∈ S, q ∈ s.primeFactors := fun q hq => hpr q (mem_insert_of_mem hq)
      have hco : (p ^ s.factorization p).Coprime (∏ q ∈ S, q ^ s.factorization q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hS q hq)
        have hne : p ≠ q := fun heq => hp (heq ▸ hq)
        exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
      rw [prod_insert hp, prod_insert hp]
      change f (p ^ s.factorization p * ∏ q ∈ S, q ^ s.factorization q) = _
      rw [show f (p ^ s.factorization p * ∏ q ∈ S, q ^ s.factorization q) =
          f (p ^ s.factorization p) * f (∏ q ∈ S, q ^ s.factorization q) from hmul _ _ hco,
          ih hS]
      congr 1
      have hne0 : s.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp_mem)
      exact sum_cubefreeTwoOmega_prime_pow hpp (Nat.pos_of_ne_zero hne0)
  have hprod : ∏ p ∈ s.primeFactors, p ^ s.factorization p = s := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hs.ne'
  have hres := hind s.primeFactors (fun _ hp => hp)
  rwa [hprod] at hres

/-- General sharp bound for all positive `k`: `|convPart U k| ≤ omegaWeight (smoothPart U k)`. -/
theorem convPart_abs_le_omegaWeight (U : ℕ) {k : ℕ} (hk : 0 < k) :
    |(convPart U k : ℝ)| ≤ omegaWeight (smoothPart U k) := by
  rw [convPart_eq_convPart_smoothPart U hk]
  set s := smoothPart U k
  have hs : 0 < s := smoothPart_pos U k
  unfold convPart
  rw [Int.cast_neg, abs_neg, Int.cast_sum]
  calc
    |∑ a ∈ s.divisors with a ≤ U ^ 2, (((smallMu U * smallMu U) a : ℤ) : ℝ)|
        ≤ ∑ a ∈ s.divisors with a ≤ U ^ 2,
            |(((smallMu U * smallMu U) a : ℤ) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ s.divisors with a ≤ U ^ 2, cubefreeTwoOmega a :=
          sum_le_sum fun a _ => smallMu_sq_abs_le_cubefreeTwoOmega U a
    _ ≤ ∑ a ∈ s.divisors, cubefreeTwoOmega a := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro a _ _
          unfold cubefreeTwoOmega
          split_ifs <;> positivity
    _ = omegaWeight s := sum_cubefreeTwoOmega_eq_omegaWeight hs

/-- When `smoothPart U k` is squarefree, `|convPart U k| ≤ 3 ^ ω(smoothPart U k)`. -/
theorem convPart_abs_le_three_omega_of_squarefree {U k : ℕ} (hk : 0 < k)
    (hsq : Squarefree (smoothPart U k)) :
    |(convPart U k : ℝ)| ≤ (3 : ℝ) ^ (smoothPart U k).primeFactors.card := by
  rw [← omegaWeight_eq_three_omega_of_squarefree hsq]
  exact convPart_abs_le_omegaWeight U hk

/-- For `k > U` with squarefree `smoothPart U k`, `|shortPart U k| ≤ 3 ^ ω(smoothPart U k)`. -/
theorem shortPart_abs_le_three_omega_of_squarefree {U k : ℕ} (hk : U < k)
    (hsq : Squarefree (smoothPart U k)) :
    |(shortPart U k : ℝ)| ≤ (3 : ℝ) ^ (smoothPart U k).primeFactors.card := by
  rw [shortPart_eq_convPart_of_gt hk]
  exact convPart_abs_le_three_omega_of_squarefree (Nat.zero_lt_of_lt hk) hsq

/-- Universal bound for all positive `k`: `|convPart U k| ≤ 4 ^ ω(smoothPart U k)`. -/
theorem convPart_abs_le_four_omega (U : ℕ) {k : ℕ} (hk : 0 < k) :
    |(convPart U k : ℝ)| ≤ (4 : ℝ) ^ (smoothPart U k).primeFactors.card :=
  (convPart_abs_le_omegaWeight U hk).trans (omegaWeight_le_four_omega _)

/-- Combined tightened cap: `1` when `k_s ≤ U`, else `omegaWeight k_s`. -/
theorem convPart_abs_le_smoothCapOmega (U : ℕ) {k : ℕ} (hk : 0 < k) :
    |(convPart U k : ℝ)| ≤ smoothCapOmega U k := by
  unfold smoothCapOmega
  split_ifs with hs
  · rw [convPart_of_smoothPart_le hk hs, Int.cast_neg, abs_neg]
    exact mu_bound (smoothPart U k)
  · exact convPart_abs_le_omegaWeight U hk

/-- For `U < k`, `|shortPart U k| ≤ smoothCapOmega U k`. -/
theorem shortPart_abs_le_smoothCapOmega {U k : ℕ} (hk : U < k) :
    |(shortPart U k : ℝ)| ≤ smoothCapOmega U k := by
  rw [shortPart_eq_convPart_of_gt hk]
  exact convPart_abs_le_smoothCapOmega U (Nat.zero_lt_of_lt hk)

/-- Exact factorization on squares of squarefree numbers: explains why
`Squarefree (smoothPart U k)` is sharp and cannot be dropped for `3 ^ ω(k_s)`
(at `r = 17` closely clustered primes, `C(16,8)^2 = 165636900 > 129140163 = 3^17`). -/
theorem convPart_sq_eq_neg_sq {U r : ℕ} (hr : Squarefree r) :
    convPart U (r ^ 2) = -(∑ x ∈ r.divisors with x ≤ U, μ x) ^ 2 := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hr2p : 0 < r ^ 2 := pow_pos (Nat.pos_of_ne_zero hr0) 2
  unfold convPart
  congr 1
  have h1 : (∑ a ∈ (r ^ 2).divisors with a ≤ U ^ 2, (smallMu U * smallMu U) a) =
      ∑ a ∈ (r ^ 2).divisors, (smallMu U * smallMu U) a := by
    apply sum_subset (filter_subset _ _)
    intro a ha hna
    have hgt : U ^ 2 < a := lt_of_not_ge (fun hle => hna (mem_filter.mpr ⟨ha, hle⟩))
    rw [mul_apply]
    apply sum_eq_zero
    intro x hx
    have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases hx1 : x.1 ≤ U
    · by_cases hx2 : x.2 ≤ U
      · exfalso
        have : a ≤ U ^ 2 := by
          rw [← hmul, pow_two]
          exact Nat.mul_le_mul hx1 hx2
        omega
      · exact mul_eq_zero_of_right _ (if_neg hx2)
    · exact mul_eq_zero_of_left (if_neg hx1) _
  rw [h1]
  have hsq_sum : (∑ x ∈ r.divisors with x ≤ U, μ x) ^ 2 =
      ∑ x ∈ r.divisors ×ˢ r.divisors, smallMu U x.1 * smallMu U x.2 := by
    rw [pow_two, sum_mul_sum, ← sum_product']
    have hsub : (r.divisors.filter (· ≤ U)) ×ˢ (r.divisors.filter (· ≤ U)) ⊆
        r.divisors ×ˢ r.divisors :=
      product_subset_product (filter_subset _ _) (filter_subset _ _)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro x hx
      have h1u : x.1 ≤ U := (mem_filter.mp (mem_product.mp hx).1).2
      have h2u : x.2 ≤ U := (mem_filter.mp (mem_product.mp hx).2).2
      change μ x.1 * μ x.2 = (if x.1 ≤ U then μ x.1 else 0) * (if x.2 ≤ U then μ x.2 else 0)
      rw [if_pos h1u, if_pos h2u]
    · intro x hx hnx
      by_cases h1u : x.1 ≤ U
      · have h2n : ¬x.2 ≤ U := fun h2u =>
          hnx (mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hx).1, h1u⟩,
                                 mem_filter.mpr ⟨(mem_product.mp hx).2, h2u⟩⟩)
        exact mul_eq_zero_of_right _ (if_neg h2n)
      · exact mul_eq_zero_of_left (if_neg h1u) _
  rw [hsq_sum]
  have hfib : (∑ x ∈ r.divisors ×ˢ r.divisors, smallMu U x.1 * smallMu U x.2) =
      ∑ a ∈ (r ^ 2).divisors,
        ∑ x ∈ (r.divisors ×ˢ r.divisors).filter (fun x => x.1 * x.2 = a),
          smallMu U x.1 * smallMu U x.2 := by
    symm
    apply sum_fiberwise_of_maps_to
    intro x hx
    have h1d : x.1 ∣ r := (Nat.mem_divisors.mp (mem_product.mp hx).1).1
    have h2d : x.2 ∣ r := (Nat.mem_divisors.mp (mem_product.mp hx).2).1
    exact Nat.mem_divisors.mpr ⟨by rw [pow_two]; exact mul_dvd_mul h1d h2d, hr2p.ne'⟩
  rw [hfib]
  apply sum_congr rfl
  intro a ha
  rw [mul_apply]
  have ha0 : a ≠ 0 := by
    intro hz; subst hz
    exact hr2p.ne' (zero_dvd_iff.mp (Nat.mem_divisors.mp ha).1)
  have hsub : (r.divisors ×ˢ r.divisors).filter (fun x => x.1 * x.2 = a) ⊆
      a.divisorsAntidiagonal := by
    intro x hx
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hx).2, ha0⟩
  symm
  apply sum_subset hsub
  intro x hx hnx
  have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hnot_both : ¬(x.1 ∣ r ∧ x.2 ∣ r) := by
    rintro ⟨h1d, h2d⟩
    exact hnx (mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨h1d, hr0⟩, Nat.mem_divisors.mpr ⟨h2d, hr0⟩⟩, hmul⟩)
  by_cases hsq1 : Squarefree x.1
  · by_cases hsq2 : Squarefree x.2
    · exfalso
      apply hnot_both
      have had : x.1 * x.2 ∣ r ^ 2 := by rw [hmul]; exact (Nat.mem_divisors.mp ha).1
      have hdv : ∀ y : ℕ, Squarefree y → y ∣ r ^ 2 → y ∣ r := by
        intro y hys hyd
        have hy_eq : ∏ p ∈ y.primeFactors, p = y := by
          have h0 := Nat.prod_factorization_pow_eq_self hys.ne_zero
          have h1 : ∏ p ∈ y.primeFactors, p ^ y.factorization p = y := by
            simpa [Finsupp.prod, Nat.support_factorization] using h0
          calc
            ∏ p ∈ y.primeFactors, p
                = ∏ p ∈ y.primeFactors, p ^ y.factorization p := by
                  apply prod_congr rfl; intro p hp
                  have hmem := Nat.mem_primeFactors.mp hp
                  rw [Nat.factorization_eq_one_of_squarefree hys hmem.1 hmem.2.1, pow_one]
            _ = y := h1
        rw [← hy_eq]
        have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ r) → (∏ p ∈ S, p) ∣ r := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert p S hp ih =>
            intro hpr hdr
            rw [prod_insert hp]
            have hpp := hpr p (mem_insert_self p S)
            have hco : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hpp (hpr q (mem_insert_of_mem hq))).mpr (fun he => hp (he ▸ hq))
            exact hco.mul_dvd_of_dvd_of_dvd (hdr p (mem_insert_self p S))
              (ih (fun q hq => hpr q (mem_insert_of_mem hq)) (fun q hq => hdr q (mem_insert_of_mem hq)))
        exact hind y.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans hyd))
      exact ⟨hdv x.1 hsq1 ((dvd_mul_right _ _).trans had),
             hdv x.2 hsq2 ((dvd_mul_left _ _).trans had)⟩
    · have hm2 : smallMu U x.2 = 0 := by
        change (if x.2 ≤ U then μ x.2 else 0) = 0
        split_ifs
        · exact moebius_eq_zero_of_not_squarefree hsq2
        · rfl
      simp [hm2]
  · have hm1 : smallMu U x.1 = 0 := by
      change (if x.1 ≤ U then μ x.1 else 0) = 0
      split_ifs
      · exact moebius_eq_zero_of_not_squarefree hsq1
      · rfl
    simp [hm1]

/-- Elementary harmonic bound: `∑_{n=1}^M 1/n ≤ 1 + log M`. -/
theorem harmonic_sum_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ)) ≤ 1 + log M := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h0 : M = 0
    · subst h0; simp
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero h0
    have hset : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hset, sum_insert (by simp)]
    have hstep : 1 / ((M + 1 : ℕ) : ℝ) ≤ log (M + 1 : ℕ) - log (M : ℝ) := by
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hM1p : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hlog : log ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤ (M : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hMp hM1p)
      rw [log_div hMp.ne' hM1p.ne'] at hlog
      have hdiff : (M : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = -(1 / ((M + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith [ih hM1]

/-- Direct double-sum expansion of `convPart U k` for all positive `k`. -/
theorem convPart_eq_double_sum_pos (U : ℕ) {k : ℕ} (hk : 0 < k) :
    convPart U k = - ∑ x1 ∈ Icc 1 U, ∑ x2 ∈ Icc 1 U,
      if x1 * x2 ∣ k then μ x1 * μ x2 else 0 := by
  unfold convPart
  congr 1
  calc
    ∑ a ∈ k.divisors with a ≤ U ^ 2, (smallMu U * smallMu U) a
        = ∑ a ∈ k.divisors with a ≤ U ^ 2,
            ∑ x ∈ a.divisorsAntidiagonal, smallMu U x.1 * smallMu U x.2 := by
          apply sum_congr rfl; intro a _; exact mul_apply
    _ = ∑ a ∈ k.divisors with a ≤ U ^ 2,
          ∑ x ∈ (Icc 1 U ×ˢ Icc 1 U).filter (fun x => x.1 * x.2 = a),
            μ x.1 * μ x.2 := by
          apply sum_congr rfl
          intro a ha
          have hap : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp ha).1).1 hk
          have hsub : (Icc 1 U ×ˢ Icc 1 U).filter (fun x => x.1 * x.2 = a) ⊆
              a.divisorsAntidiagonal := by
            intro x hx
            exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hx).2, hap.ne'⟩
          symm
          calc
            ∑ x ∈ (Icc 1 U ×ˢ Icc 1 U).filter (fun x => x.1 * x.2 = a), μ x.1 * μ x.2
                = ∑ x ∈ (Icc 1 U ×ˢ Icc 1 U).filter (fun x => x.1 * x.2 = a),
                    smallMu U x.1 * smallMu U x.2 := by
                  apply sum_congr rfl
                  intro x hx
                  have hm := mem_product.mp (mem_filter.mp hx).1
                  have h1 : x.1 ≤ U := (mem_Icc.mp hm.1).2
                  have h2 : x.2 ≤ U := (mem_Icc.mp hm.2).2
                  change μ x.1 * μ x.2 =
                    (if x.1 ≤ U then μ x.1 else 0) * (if x.2 ≤ U then μ x.2 else 0)
                  rw [if_pos h1, if_pos h2]
            _ = ∑ x ∈ a.divisorsAntidiagonal, smallMu U x.1 * smallMu U x.2 := by
                  apply sum_subset hsub
                  intro x hx hnx
                  have hmul : x.1 * x.2 = a := (Nat.mem_divisorsAntidiagonal.mp hx).1
                  have h1p : 1 ≤ x.1 := Nat.pos_of_mul_pos_right (hmul.symm ▸ hap)
                  have h2p : 1 ≤ x.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ hap)
                  by_cases h1u : x.1 ≤ U
                  · have h2n : ¬x.2 ≤ U := fun h2u =>
                      hnx (mem_filter.mpr ⟨mem_product.mpr
                        ⟨mem_Icc.mpr ⟨h1p, h1u⟩, mem_Icc.mpr ⟨h2p, h2u⟩⟩, hmul⟩)
                    exact mul_eq_zero_of_right _ (if_neg h2n)
                  · exact mul_eq_zero_of_left (if_neg h1u) _
    _ = ∑ x ∈ (Icc 1 U ×ˢ Icc 1 U).filter (fun x => x.1 * x.2 ∣ k), μ x.1 * μ x.2 := by
          have hfw := sum_fiberwise_of_maps_to
            (s := (Icc 1 U ×ˢ Icc 1 U).filter (fun x => x.1 * x.2 ∣ k))
            (t := k.divisors.filter (· ≤ U ^ 2))
            (g := fun x => x.1 * x.2)
            (f := fun x => μ x.1 * μ x.2)
            (fun x hx => by
              have hm := mem_product.mp (mem_filter.mp hx).1
              have hdv : x.1 * x.2 ∣ k := (mem_filter.mp hx).2
              have hle : x.1 * x.2 ≤ U ^ 2 := by
                rw [pow_two]; exact Nat.mul_le_mul (mem_Icc.mp hm.1).2 (mem_Icc.mp hm.2).2
              exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, hk.ne'⟩, hle⟩)
          rw [← hfw]
          apply sum_congr rfl; intro a ha
          apply sum_congr _ (fun _ _ => rfl)
          ext x; simp only [mem_filter]
          constructor
          · rintro ⟨hx, heq⟩; exact ⟨⟨hx, heq ▸ (Nat.mem_divisors.mp (mem_filter.mp ha).1).1⟩, heq⟩
          · rintro ⟨⟨hx, _⟩, heq⟩; exact ⟨hx, heq⟩
    _ = ∑ x1 ∈ Icc 1 U, ∑ x2 ∈ Icc 1 U, if x1 * x2 ∣ k then μ x1 * μ x2 else 0 := by
          rw [sum_filter, sum_product]

/-- Constant-1 harmonic average bound saving a full `log` factor over `τ(k_s)^2`:
`∑_{k=1}^K |convPart U k| / k ≤ (1 + log U)^2 * (1 + log K)`. -/
theorem convPart_harmonic_le_log_cubed {U K : ℕ} (hU : 1 ≤ U) (hK : 1 ≤ K) :
    (∑ k ∈ Icc 1 K, |(convPart U k : ℝ)| / (k : ℝ)) ≤
      (1 + log U) ^ 2 * (1 + log K) := by
  have hpoint (k : ℕ) (hk : k ∈ Icc 1 K) :
      |(convPart U k : ℝ)| ≤
        ∑ x1 ∈ Icc 1 U, ∑ x2 ∈ Icc 1 U, if x1 * x2 ∣ k then (1 : ℝ) else 0 := by
    have hkp : 0 < k := (mem_Icc.mp hk).1
    rw [convPart_eq_double_sum_pos U hkp, Int.cast_neg, abs_neg, Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x1 _
    rw [Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x2 _
    split_ifs
    · rw [Int.cast_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound x1)).trans (mu_bound x2)
    · norm_num
  have hdiv_sum (d : ℕ) (hd : 1 ≤ d) :
      (∑ k ∈ Icc 1 K, if d ∣ k then (1 : ℝ) / (k : ℝ) else 0) ≤
        (1 / (d : ℝ)) * (1 + log K) := by
    rw [← sum_filter]
    have hbij : (∑ k ∈ (Icc 1 K).filter (d ∣ ·), (1 : ℝ) / (k : ℝ)) =
        ∑ m ∈ Icc 1 (K / d), (1 : ℝ) / ((d * m : ℕ) : ℝ) := by
      refine (sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_).symm
      · intro m hm
        have hmr := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hmr.1,
          (Nat.le_div_iff_mul_le hd).mp hmr.2 |> fun t => by rwa [mul_comm] at t⟩, dvd_mul_right d m⟩
      · intro m1 _ m2 _ heq
        exact Nat.eq_of_mul_eq_mul_left hd heq
      · intro k hk
        have hkm := mem_filter.mp hk
        have hkr := mem_Icc.mp hkm.1
        obtain ⟨m, rfl⟩ := hkm.2
        have hmp : 1 ≤ m := Nat.pos_of_mul_pos_left hkr.1
        have hml : m ≤ K / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hkr.2)
        exact ⟨m, mem_Icc.mpr ⟨hmp, hml⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    calc
      ∑ m ∈ Icc 1 (K / d), (1 : ℝ) / ((d * m : ℕ) : ℝ)
          = (1 / (d : ℝ)) * ∑ m ∈ Icc 1 (K / d), (1 : ℝ) / (m : ℝ) := by
            rw [mul_sum]
            apply sum_congr rfl; intro m _
            rw [Nat.cast_mul]; ring
      _ ≤ (1 / (d : ℝ)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg
              (Icc_subset_Icc_right (Nat.div_le_self K d)) (fun _ _ _ => by positivity)
      _ ≤ (1 / (d : ℝ)) * (1 + log K) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hK) (by positivity)
  calc
    ∑ k ∈ Icc 1 K, |(convPart U k : ℝ)| / (k : ℝ)
        ≤ ∑ k ∈ Icc 1 K, (∑ x1 ∈ Icc 1 U, ∑ x2 ∈ Icc 1 U,
            if x1 * x2 ∣ k then (1 : ℝ) / (k : ℝ) else 0) := by
          apply sum_le_sum
          intro k hk
          have := div_le_div_of_nonneg_right (hpoint k hk) (Nat.cast_nonneg k)
          apply this.trans_eq
          rw [sum_div]
          apply sum_congr rfl; intro x1 _
          rw [sum_div]
          apply sum_congr rfl; intro x2 _
          split_ifs <;> simp
    _ = ∑ x1 ∈ Icc 1 U, ∑ x2 ∈ Icc 1 U,
          ∑ k ∈ Icc 1 K, if x1 * x2 ∣ k then (1 : ℝ) / (k : ℝ) else 0 := by
          rw [sum_comm]
          apply sum_congr rfl; intro x1 _
          exact sum_comm
    _ ≤ ∑ x1 ∈ Icc 1 U, ∑ x2 ∈ Icc 1 U,
          (1 / ((x1 * x2 : ℕ) : ℝ)) * (1 + log K) := by
          apply sum_le_sum; intro x1 hx1
          apply sum_le_sum; intro x2 hx2
          exact hdiv_sum (x1 * x2) (Nat.mul_pos (mem_Icc.mp hx1).1 (mem_Icc.mp hx2).1)
    _ = (∑ x1 ∈ Icc 1 U, (1 : ℝ) / (x1 : ℝ)) ^ 2 * (1 + log K) := by
          rw [pow_two, sum_mul_sum, sum_mul]
          apply sum_congr rfl; intro x1 _
          rw [sum_mul]
          apply sum_congr rfl; intro x2 _
          rw [Nat.cast_mul]; ring
    _ ≤ (1 + log U) ^ 2 * (1 + log K) := by
          have hlogK : 0 ≤ 1 + log K := by
            linarith [log_nonneg (show (1 : ℝ) ≤ K by exact_mod_cast hK)]
          have hH := harmonic_sum_le_one_add_log hU
          have hHnn : 0 ≤ ∑ x1 ∈ Icc 1 U, (1 : ℝ) / (x1 : ℝ) :=
            sum_nonneg fun _ _ => by positivity
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hHnn hH 2) hlogK

/-- Smooth harmonic bound using the tightened `smoothCapOmega` cap. -/
theorem smooth_harmonic_omega_bound (s : Predicates) (w : ℕ → ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |term (actualCut s) (high w) convTypeI N| ≤
      2 * (N : ℝ) * smoothHarmonicOmegaWeight (actualCut s N).U N * highHarmonic w N := by
  have hrow (q : ℕ) (hq : q ∈ band N) :
      |applyRow (high w N) (convTypeI (actualCut s N)) (companion q)| ≤
        ∑ D ∈ Icc 1 (2 * N), if D ∣ companion q then
          |high w N D| * smoothCapOmega (actualCut s N).U (companion q / D) else 0 := by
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
        apply mul_le_mul _ (convPart_abs_le_smoothCapOmega (actualCut s N).U kp)
          (abs_nonneg _) (abs_nonneg _)
        exact mul_le_of_le_one_right (abs_nonneg _) (mu_bound D)
      · rw [abs_zero]
        exact mul_nonneg (abs_nonneg _) (smoothCapOmega_nonneg _ _)
    · rw [if_neg dv, if_neg dv, abs_zero]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hrow).trans
  rw [sum_comm, highHarmonic, mul_sum]
  apply sum_le_sum
  intro D hd
  have dp : 0 < D := (mem_Icc.mp hd).1
  rw [← sum_filter, ← mul_sum]
  by_cases hhi : ceilingD N < (D : ℝ)
  · have hcp : 0 < ceilingD N := by unfold ceilingD; positivity
    let f (q : ℕ) := companion q / D
    have inj : Set.InjOn f ↑(hits N D) := by
      intro q h r k eq
      have p := (mem_filter.mp (mem_filter.mp h).1).2.pos
      have t := (mem_filter.mp (mem_filter.mp k).1).2.pos
      have e := congrArg (D * ·) eq
      change D * (companion q / D) = D * (companion r / D) at e
      rw [Nat.mul_div_cancel' (mem_filter.mp h).2, Nat.mul_div_cancel' (mem_filter.mp k).2] at e
      unfold companion at e; omega
    let S := (hits N D).image f
    have hsub1 : S ⊆ (Icc 1 (2 * N / D)).filter Odd := by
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
    have hsub2 : (Icc 1 (2 * N / D)).filter Odd ⊆ (Icc 1 (highKCap N)).filter Odd := by
      apply filter_subset_filter
      apply Icc_subset_Icc_right
      unfold highKCap
      apply Nat.le_floor
      have h1 : ((2 * N / D : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * N) D
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hcp hhi.le)
    have hbound : (∑ q ∈ hits N D, smoothCapOmega (actualCut s N).U (companion q / D)) ≤
        2 * (N : ℝ) / (D : ℝ) * smoothHarmonicOmegaWeight (actualCut s N).U N := by
      rw [show (∑ q ∈ hits N D, smoothCapOmega (actualCut s N).U (companion q / D)) =
        ∑ x ∈ S, smoothCapOmega (actualCut s N).U x from
        (sum_image (f := smoothCapOmega (actualCut s N).U) inj).symm]
      calc
        ∑ x ∈ S, smoothCapOmega (actualCut s N).U x
            ≤ ∑ x ∈ (Icc 1 (2 * N / D)).filter Odd,
                smoothCapOmega (actualCut s N).U x :=
              sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => smoothCapOmega_nonneg _ _)
        _ ≤ ∑ x ∈ (Icc 1 (2 * N / D)).filter Odd,
              2 * (N : ℝ) / (D : ℝ) * (smoothCapOmega (actualCut s N).U x / (x : ℝ)) := by
              apply sum_le_sum
              intro x hx
              have hxr := mem_Icc.mp (mem_filter.mp hx).1
              have hxp : 0 < (x : ℝ) := by exact_mod_cast hxr.1
              have hxle : (x : ℝ) ≤ 2 * (N : ℝ) / (D : ℝ) := by
                rw [le_div_iff₀ (by positivity)]
                exact_mod_cast ((Nat.le_div_iff_mul_le dp).mp hxr.2)
              calc
                smoothCapOmega (actualCut s N).U x
                    = (x : ℝ) * (smoothCapOmega (actualCut s N).U x / (x : ℝ)) := by field_simp
                _ ≤ 2 * (N : ℝ) / (D : ℝ) * (smoothCapOmega (actualCut s N).U x / (x : ℝ)) :=
                  mul_le_mul_of_nonneg_right hxle
                    (div_nonneg (smoothCapOmega_nonneg _ _) hxp.le)
        _ ≤ 2 * (N : ℝ) / (D : ℝ) * smoothHarmonicOmegaWeight (actualCut s N).U N := by
              rw [← mul_sum]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact sum_le_sum_of_subset_of_nonneg hsub2
                (fun x _ _ => div_nonneg (smoothCapOmega_nonneg _ _) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (by ring)
  · have hzero : high w N D = 0 := if_neg hhi
    simp [hzero]

/-- Multiplicative Euler factor positivity. -/
theorem eulerFactorU_nonneg (U p : ℕ) (hp : p.Prime) : 0 ≤ eulerFactorU U p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  unfold eulerFactorU
  split_ifs <;> positivity

theorem omegaWeight_smoothPart_mul_of_coprime (U : ℕ) {a b : ℕ} (hco : a.Coprime b) :
    omegaWeight (smoothPart U (a * b)) =
      omegaWeight (smoothPart U a) * omegaWeight (smoothPart U b) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, Nat.coprime_zero_left] at hco ⊢; subst hco; simp [smoothPart, omegaWeight]
  by_cases hb : b = 0
  · subst hb; simp only [mul_zero, Nat.coprime_zero_right] at hco ⊢; subst hco; simp [smoothPart, omegaWeight]
  have hsp : smoothPart U (a * b) = smoothPart U a * smoothPart U b := by
    unfold smoothPart
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
        (hco.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
    rw [Nat.primeFactors_mul ha hb, filter_union,
        prod_union (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    · apply prod_congr rfl; intro p hp
      have hpa := (mem_filter.mp hp).1
      have hnot : ¬p ∣ b := fun hd => (Finset.disjoint_left.mp hdisj hpa)
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpa, hd, hb⟩)
      rw [Nat.factorization_mul ha hb]; simp [Nat.factorization_eq_zero_of_not_dvd hnot]
    · apply prod_congr rfl; intro p hp
      have hpb := (mem_filter.mp hp).1
      have hnot : ¬p ∣ a := fun hd => (Finset.disjoint_right.mp hdisj hpb)
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpb, hd, ha⟩)
      rw [Nat.factorization_mul ha hb]; simp [Nat.factorization_eq_zero_of_not_dvd hnot]
  rw [hsp]
  have hco_s : (smoothPart U a).Coprime (smoothPart U b) :=
    (hco.coprime_dvd_left (smoothPart_dvd U (Nat.pos_of_ne_zero ha))).coprime_dvd_right
      (smoothPart_dvd U (Nat.pos_of_ne_zero hb))
  have hs_a : smoothPart U a ≠ 0 := (smoothPart_pos U a).ne'
  have hs_b : smoothPart U b ≠ 0 := (smoothPart_pos U b).ne'
  have hdisj : Disjoint (smoothPart U a).primeFactors (smoothPart U b).primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
      (hco_s.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
  unfold omegaWeight
  rw [Nat.primeFactors_mul hs_a hs_b, prod_union hdisj]
  congr 1
  · apply prod_congr rfl; intro p hp
    have hnot : ¬p ∣ smoothPart U b := fun hd => (Finset.disjoint_left.mp hdisj hp)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hs_b⟩)
    rw [Nat.factorization_mul hs_a hs_b]; simp [Nat.factorization_eq_zero_of_not_dvd hnot]
  · apply prod_congr rfl; intro p hp
    have hnot : ¬p ∣ smoothPart U a := fun hd => (Finset.disjoint_right.mp hdisj hp)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hs_a⟩)
    rw [Nat.factorization_mul hs_a hs_b]; simp [Nat.factorization_eq_zero_of_not_dvd hnot]

/-! ## Section 2: `e > (log N)^{B'}` `1/e^2`-tail truncation and cancellation -/

/-- Elementary `1/e^2` telescoping tail bound: `∑_{e = E0+1}^M 1/e^2 ≤ 1/E0`. -/
theorem inv_sq_tail_le {E0 M : ℕ} (hE0 : 1 ≤ E0) :
    (∑ e ∈ Icc (E0 + 1) M, (1 : ℝ) / ((e : ℝ) ^ 2)) ≤ 1 / (E0 : ℝ) := by
  by_cases hlt : M < E0 + 1
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  have htele : ∀ n : ℕ, E0 + 1 ≤ n →
      (∑ e ∈ Icc (E0 + 1) n, (1 : ℝ) / (((e : ℝ) - 1) * (e : ℝ))) =
        1 / (E0 : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      by_cases hnb : n + 1 = E0 + 1
      · rw [hnb, Icc_self, sum_singleton]
        have hEp : (E0 : ℝ) ≠ 0 := by exact_mod_cast (show E0 ≠ 0 by omega)
        have hE1p : (E0 : ℝ) + 1 ≠ 0 := by positivity
        push_cast; rw [show (E0 : ℝ) + 1 - 1 = (E0 : ℝ) by ring]; field_simp; ring
      · have hns : Icc (E0 + 1) (n + 1) = insert (n + 1) (Icc (E0 + 1) n) := by
          ext e; simp only [mem_Icc, mem_insert]; omega
        rw [hns, sum_insert (by simp), ihn (by omega)]
        have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hn1p : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast; rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring]; field_simp; ring
  have hle : (∑ e ∈ Icc (E0 + 1) M, (1 : ℝ) / ((e : ℝ) ^ 2)) ≤
      ∑ e ∈ Icc (E0 + 1) M, (1 : ℝ) / (((e : ℝ) - 1) * (e : ℝ)) := by
    apply sum_le_sum
    intro e he
    have he2 : (2 : ℝ) ≤ (e : ℝ) := by
      exact_mod_cast (show 2 ≤ e by have := (mem_Icc.mp he).1; omega)
    apply div_le_div_of_nonneg_left zero_le_one (by nlinarith)
    nlinarith
  rw [htele M (by omega)] at hle
  linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

/-- Explicit elementary divisor bound: `tau e ≤ 2 * √e` for every `e ≥ 1`. -/
theorem tau_le_two_sqrt {e : ℕ} (he : 1 ≤ e) : tau e ≤ 2 * Real.sqrt e := by
  let S := Icc 1 (Nat.sqrt e)
  have hcov : e.divisors ⊆ S ∪ S.image (fun d => e / d) := by
    intro d hd
    have hdv : d ∣ e := (Nat.mem_divisors.mp hd).1
    have hdp : 1 ≤ d := Nat.pos_of_dvd_of_pos hdv he
    by_cases hle : d ≤ Nat.sqrt e
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdp, hle⟩)
    · apply mem_union_right
      have hq_le : e / d ≤ Nat.sqrt e := by
        rw [Nat.le_sqrt]
        have hgt : Nat.sqrt e + 1 ≤ d := by omega
        have hmul : (e / d) * d = e := Nat.div_mul_cancel hdv
        have hsq : d * d > e := by
          have := Nat.lt_succ_sqrt e
          nlinarith
        nlinarith
      have hq_pos : 1 ≤ e / d := Nat.div_pos (Nat.le_of_dvd he hdv) hdp
      exact mem_image.mpr ⟨e / d, mem_Icc.mpr ⟨hq_pos, hq_le⟩, Nat.div_div_self hdv (by omega)⟩
  have hcard : e.divisors.card ≤ 2 * Nat.sqrt e := by
    calc
      e.divisors.card ≤ (S ∪ S.image (fun d => e / d)).card := card_le_card hcov
      _ ≤ S.card + (S.image (fun d => e / d)).card := card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
      _ = 2 * Nat.sqrt e := by simp [S]; ring
  unfold tau
  have hsr : (Nat.sqrt e : ℝ) ≤ Real.sqrt e := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt e * Nat.sqrt e ≤ e := Nat.sqrt_le e
    have hsq_r : (Nat.sqrt e : ℝ) * (Nat.sqrt e : ℝ) ≤ (e : ℝ) := by exact_mod_cast hsq
    nlinarith
  exact (by exact_mod_cast hcard : (e.divisors.card : ℝ) ≤ 2 * (Nat.sqrt e : ℝ)).trans (by linarith)

/-- Telescoping `e^{-3/2}` tail bound: `∑_{e = E0+1}^M 1 / e^{3/2} ≤ 2 / √E0`. -/
theorem inv_rpow_three_halves_tail_le {E0 M : ℕ} (hE0 : 1 ≤ E0) :
    (∑ e ∈ Icc (E0 + 1) M, (1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2))) ≤ 2 / Real.sqrt E0 := by
  by_cases hlt : M < E0 + 1
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  have hstep (e : ℕ) (he : 2 ≤ e) :
      (1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2)) ≤
        2 / Real.sqrt (e - 1 : ℕ) - 2 / Real.sqrt e := by
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
    have hprev_pos : (0 : ℝ) < ((e - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < e - 1 by omega)
    have hsp : 0 < Real.sqrt e := Real.sqrt_pos.mpr he_pos
    have hsm : 0 < Real.sqrt (e - 1 : ℕ) := Real.sqrt_pos.mpr hprev_pos
    have hrpow : (e : ℝ) ^ ((3 : ℝ) / 2) = (e : ℝ) * Real.sqrt e := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add he_pos, rpow_one]
    have hdiff_sq : (Real.sqrt e - Real.sqrt (e - 1 : ℕ)) *
        (Real.sqrt e + Real.sqrt (e - 1 : ℕ)) = 1 := by
      have : Real.sqrt e ^ 2 - Real.sqrt (e - 1 : ℕ) ^ 2 = 1 := by
        rw [Real.sq_sqrt he_pos.le, Real.sq_sqrt hprev_pos.le]
        rw [Nat.cast_sub (show 1 ≤ e by omega), Nat.cast_one]
        ring
      linarith
    have hle_sum : Real.sqrt e + Real.sqrt (e - 1 : ℕ) ≤ 2 * Real.sqrt e := by
      have : Real.sqrt (e - 1 : ℕ) ≤ Real.sqrt e :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show e - 1 ≤ e by omega))
      linarith
    have hsub_ge : 1 / (2 * Real.sqrt e) ≤ Real.sqrt e - Real.sqrt (e - 1 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hprev_le : Real.sqrt (e - 1 : ℕ) ≤ Real.sqrt e :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show e - 1 ≤ e by omega))
    rw [hrpow]
    have hrhs : 2 / Real.sqrt (e - 1 : ℕ) - 2 / Real.sqrt e =
        2 * (Real.sqrt e - Real.sqrt (e - 1 : ℕ)) / (Real.sqrt (e - 1 : ℕ) * Real.sqrt e) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ (mul_pos he_pos hsp) (mul_pos hsm hsp)]
    have h1 : Real.sqrt (e - 1 : ℕ) * Real.sqrt e ≤ (e : ℝ) := by
      calc
        Real.sqrt (e - 1 : ℕ) * Real.sqrt e ≤ Real.sqrt e * Real.sqrt e :=
          mul_le_mul_of_nonneg_right hprev_le hsp.le
        _ = (e : ℝ) := Real.mul_self_sqrt he_pos.le
    calc
      1 * (Real.sqrt (e - 1 : ℕ) * Real.sqrt e) ≤ (e : ℝ) := by linarith
      _ = (e : ℝ) * (2 * (1 / (2 * Real.sqrt e)) * Real.sqrt e) := by field_simp
      _ ≤ (e : ℝ) * (2 * (Real.sqrt e - Real.sqrt (e - 1 : ℕ)) * Real.sqrt e) := by
          apply mul_le_mul_of_nonneg_left _ he_pos.le
          apply mul_le_mul_of_nonneg_right _ hsp.le
          linarith
      _ = 2 * (Real.sqrt e - Real.sqrt (e - 1 : ℕ)) * ((e : ℝ) * Real.sqrt e) := by ring
  have htele : ∀ n : ℕ, E0 + 1 ≤ n →
      (∑ e ∈ Icc (E0 + 1) n, (2 / Real.sqrt (e - 1 : ℕ) - 2 / Real.sqrt e)) =
        2 / Real.sqrt E0 - 2 / Real.sqrt n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      by_cases hnb : n + 1 = E0 + 1
      · rw [hnb, Icc_self, sum_singleton, Nat.add_sub_cancel]
      · have hns : Icc (E0 + 1) (n + 1) = insert (n + 1) (Icc (E0 + 1) n) := by
          ext e; simp only [mem_Icc, mem_insert]; omega
        rw [hns, sum_insert (by simp), ihn (by omega), Nat.add_sub_cancel]
        ring
  calc
    ∑ e ∈ Icc (E0 + 1) M, (1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2))
        ≤ ∑ e ∈ Icc (E0 + 1) M, (2 / Real.sqrt (e - 1 : ℕ) - 2 / Real.sqrt e) :=
          sum_le_sum fun e he => hstep e (by have := (mem_Icc.mp he).1; omega)
    _ = 2 / Real.sqrt E0 - 2 / Real.sqrt M := htele M (by omega)
    _ ≤ 2 / Real.sqrt E0 := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt M by positivity]

/-- Quantitative `τ(e)^K / e^2` tail bound whenever `τ(e)^K ≤ e^{1/2}` on `(E0, M]`. -/
theorem tau_pow_inv_sq_tail_of_rpow {K E0 M : ℕ} (hE0 : 1 ≤ E0)
    (hbd : ∀ e ∈ Icc (E0 + 1) M, tau e ^ K ≤ (e : ℝ) ^ ((1 : ℝ) / 2)) :
    (∑ e ∈ Icc (E0 + 1) M, tau e ^ K / ((e : ℝ) ^ 2)) ≤ 2 / Real.sqrt E0 := by
  calc
    ∑ e ∈ Icc (E0 + 1) M, tau e ^ K / ((e : ℝ) ^ 2)
        ≤ ∑ e ∈ Icc (E0 + 1) M, (1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2)) := by
          apply sum_le_sum
          intro e he
          have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by have := (mem_Icc.mp he).1; omega)
          calc
            tau e ^ K / ((e : ℝ) ^ 2)
                ≤ (e : ℝ) ^ ((1 : ℝ) / 2) / ((e : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (hbd e he) (by positivity)
            _ = (1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2)) := by
                  rw [← rpow_natCast (e : ℝ) 2, ← rpow_sub he_pos]
                  rw [show (1 : ℝ) / 2 - (2 : ℕ) = -((3 : ℝ) / 2) by norm_num, rpow_neg he_pos.le, one_div]
    _ ≤ 2 / Real.sqrt E0 := inv_rpow_three_halves_tail_le hE0

/-- Eventual `τ(e)^K / e^2` tail bound for any fixed `K : ℕ`. -/
theorem tau_pow_inv_sq_tail_eventual (K : ℕ) :
    ∀ᶠ E0 : ℕ in atTop, ∀ M : ℕ,
      (∑ e ∈ Icc (E0 + 1) M, tau e ^ K / ((e : ℝ) ^ 2)) ≤ 2 / Real.sqrt E0 := by
  let u : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (Erdos287.Scheme15Pool.divisor_bound hu)
  filter_upwards [eventually_ge_atTop (max 1 n0)] with E0 hE0 M
  have hE1 : 1 ≤ E0 := le_trans (le_max_left _ _) hE0
  have hEn : n0 ≤ E0 := le_trans (le_max_right _ _) hE0
  apply tau_pow_inv_sq_tail_of_rpow hE1
  intro e he
  have he_ge : E0 ≤ e := by have := (mem_Icc.mp he).1; omega
  have hf := hn0 e (hEn.trans he_ge) e le_rfl
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e by omega)
  calc
    tau e ^ K ≤ ((e : ℝ) ^ u) ^ K :=
      pow_le_pow_left₀ (show 0 ≤ tau e by unfold tau; positivity) hf K
    _ = (e : ℝ) ^ (u * (K : ℝ)) := by rw [← rpow_mul_natCast (by linarith)]
    _ ≤ (e : ℝ) ^ ((1 : ℝ) / 2) := by
          apply rpow_le_rpow_of_exponent_le he1
          unfold u
          have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith

/-- Square-modulus hit bound for `e^2 * D' ∣ 2q - 1`. -/
theorem e_tail_sq_hits_le {N e D' : ℕ} (he : 1 ≤ e) (hD' : 1 ≤ D') :
    ((hits N (e ^ 2 * D')).card : ℝ) ≤ 2 * (N : ℝ) / ((e : ℝ) ^ 2 * (D' : ℝ)) := by
  have h := hits_le N (e ^ 2 * D') (Nat.mul_pos (pow_pos he 2) hD')
  simpa only [Nat.cast_mul, Nat.cast_pow] using h

/-- Exact coprime-convolution expansion of `convPart U (m / D)` on odd `m`. -/
theorem convPart_open (U D m : ℕ) (dp : 0 < D) (mp : 0 < m) (odd : Odd m) :
    (if D ∣ m ∧ D.Coprime (m / D) then (convPart U (m / D) : ℝ) else 0) =
      - ∑ e ∈ D.divisors, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, if D * e * (a * b) ∣ m then (μ b : ℝ) else 0 := by
  by_cases hdm : D ∣ m
  · have hkp : 0 < m / D := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdm) mp
    have hex (e : ℕ) (he : e ∈ D.divisors) (a : ℕ) (ha : a ∈ cols U D)
        (b : ℕ) (hb : b ∈ cols U D) :
        D * e * (a * b) ∣ m ↔ e ∣ m / D ∧ a * b ∣ m / D := by
      have ha_co := (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).2
      have hb_co := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hb).2).2
      have hab_co : (a * b).Coprime D := ha_co.mul_left hb_co
      have hce : e.Coprime (a * b) := hab_co.symm.of_dvd_left (Nat.mem_divisors.mp he).1
      rw [mul_assoc, ← Nat.dvd_div_iff_mul_dvd hdm]
      exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
             fun h => hce.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have hfac : (∑ e ∈ D.divisors, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, if D * e * (a * b) ∣ m then (μ b : ℝ) else 0) =
        (∑ e ∈ D.divisors, if e ∣ m / D then (μ e : ℝ) else 0) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, if a * b ∣ m / D then (μ b : ℝ) else 0 := by
      rw [sum_mul]
      apply sum_congr rfl; intro e he
      rw [mul_sum, mul_sum]
      apply sum_congr rfl; intro a ha
      simp only [mul_sum]
      apply sum_congr rfl; intro b hb
      have hx := hex e he a ha b hb
      simp only [hx]
      by_cases h1 : e ∣ m / D <;> by_cases h2 : a * b ∣ m / D <;> simp [h1, h2]
    rw [hfac, sieve_sign D _ dp]
    by_cases hco : D.Coprime (m / D)
    · rw [if_pos ⟨hdm, hco⟩, if_pos hco, one_mul, convPart_eq_double_sum_pos U hkp,
          Int.cast_neg, Int.cast_sum]
      congr 1
      rw [cols, sum_filter]
      apply sum_congr rfl; intro a ha
      rw [sum_filter, Int.cast_sum, mul_sum]
      by_cases ha_co : a.Coprime (2 * D)
      · rw [if_pos ha_co]
        apply sum_congr rfl; intro b hb
        by_cases hdv : a * b ∣ m / D
        · have hbm : b ∣ m :=
            ((dvd_mul_left b a).trans hdv).trans (Nat.div_dvd_of_dvd hdm)
          have hb_co : b.Coprime (2 * D) := Nat.coprime_mul_iff_right.mpr
            ⟨(Nat.coprime_two_right.mpr odd).of_dvd_left hbm,
             hco.symm.of_dvd_left ((dvd_mul_left b a).trans hdv)⟩
          rw [if_pos hb_co, if_pos hdv, if_pos hdv, Int.cast_mul]
        · simp [hdv]
      · rw [if_neg ha_co]
        apply sum_eq_zero; intro b _
        by_cases hdv : a * b ∣ m / D
        · exfalso
          apply ha_co
          have ham : a ∣ m :=
            ((dvd_mul_right a b).trans hdv).trans (Nat.div_dvd_of_dvd hdm)
          exact Nat.coprime_mul_iff_right.mpr
            ⟨(Nat.coprime_two_right.mpr odd).of_dvd_left ham,
             hco.symm.of_dvd_left ((dvd_mul_right a b).trans hdv)⟩
        · simp [hdv]
    · simp [hco]
  · rw [if_neg (fun h => hdm h.1)]
    symm
    rw [neg_eq_zero]
    apply sum_eq_zero; intro e _
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro a _
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro b _
    exact if_neg (fun h => hdm ((dvd_mul_right D e).trans ((dvd_mul_right _ _).trans h)))

/-- Truncated `e ≤ E0` coprime expansion of `convTypeI`. -/
def convMainE (U E0 N : ℕ) (u : ℕ → ℝ) : ℝ :=
  - ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
      ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
        ∑ a ∈ cols U D, (μ a : ℝ) *
          ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ)

/-- Tail `e > E0` coprime expansion of `convTypeI`. -/
def convTailE (U E0 N : ℕ) (u : ℕ → ℝ) : ℝ :=
  - ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
      ∑ e ∈ D.divisors with E0 < e, (μ e : ℝ) *
        ∑ a ∈ cols U D, (μ a : ℝ) *
          ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ)

theorem convTypeI_eq_mainE_add_tailE (s : Predicates) (u : ℕ → ℝ) (N E0 : ℕ) :
    term (actualCut s) (fun _ => u) convTypeI N =
      convMainE (actualCut s N).U E0 N u + convTailE (actualCut s N).U E0 N u := by
  set U := (actualCut s N).U
  have h1 : term (actualCut s) (fun _ => u) convTypeI N =
      ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
        ∑ q ∈ band N,
          if D ∣ companion q ∧ D.Coprime (companion q / D) then
            (convPart U (companion q / D) : ℝ)
          else 0 := by
    unfold term applyRow convTypeI
    calc
      ∑ q ∈ band N, ∑ D ∈ (companion q).divisors,
          (if D.Coprime (companion q / D) then
            u D * (μ D : ℝ) * (convPart U (companion q / D) : ℝ) else 0)
          = ∑ q ∈ band N, ∑ D ∈ Icc 1 (2 * N),
              if D ∣ companion q then
                (if D.Coprime (companion q / D) then
                  u D * (μ D : ℝ) * (convPart U (companion q / D) : ℝ) else 0)
              else 0 := by
            apply sum_congr rfl; intro q hq
            have hp := (mem_filter.mp hq).2.pos
            have mp : 0 < companion q := by unfold companion; omega
            exact divisors_cut _ mp (companion_range hq).2.le
      _ = ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
            ∑ q ∈ band N,
              if D ∣ companion q ∧ D.Coprime (companion q / D) then
                (convPart U (companion q / D) : ℝ) else 0 := by
            rw [sum_comm]
            apply sum_congr rfl; intro D _
            rw [mul_sum]
            apply sum_congr rfl; intro q _
            by_cases h1 : D ∣ companion q <;> by_cases h2 : D.Coprime (companion q / D) <;>
              simp [h1, h2]
  rw [h1]
  have h2 (D : ℕ) (hD : D ∈ Icc 1 (2 * N)) :
      (∑ q ∈ band N,
          if D ∣ companion q ∧ D.Coprime (companion q / D) then
            (convPart U (companion q / D) : ℝ) else 0) =
        - ∑ e ∈ D.divisors, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ) := by
    have dp : 0 < D := (mem_Icc.mp hD).1
    have hq_eq (q : ℕ) (hq : q ∈ band N) :=
      convPart_open U D (companion q) dp
        (by have := (mem_filter.mp hq).2.pos; unfold companion; omega)
        (by have := (mem_filter.mp hq).2.pos; exact ⟨q - 1, by unfold companion; omega⟩)
    rw [sum_congr rfl hq_eq, sum_neg_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    rw [← mul_sum, sum_comm]
    congr 1
    apply sum_congr rfl; intro a _
    rw [← mul_sum, sum_comm]
    congr 1
    apply sum_congr rfl; intro b _
    rw [hits, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    apply sum_congr rfl; intro q _
    by_cases hdv : D * e * (a * b) ∣ companion q <;> simp [hdv]
  have h2' : (∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) * ∑ q ∈ band N,
      if D ∣ companion q ∧ D.Coprime (companion q / D) then
        (convPart U (companion q / D) : ℝ) else 0) =
      - ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro D hD
    rw [h2 D hD, mul_neg]
  rw [h2']
  unfold convMainE convTailE
  rw [← neg_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro D _
  rw [← mul_add]
  congr 1
  have hsplit := sum_filter_add_sum_filter_not D.divisors (· ≤ E0)
    (fun e => (μ e : ℝ) * ∑ a ∈ cols U D, (μ a : ℝ) *
      ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ))
  have hnot : D.divisors.filter (fun e => ¬e ≤ E0) = D.divisors.filter (fun e => E0 < e) := by
    ext e; simp [not_le]
  rw [hnot] at hsplit
  exact hsplit.symm

/-- Explicit `1/e^2` tail bound on `convTailE`: if `|u D| ≤ tau D ^ K` and
`tau e ^ K ≤ e^{1/2}` on `(E0, 2N]`, then the entire `e > E0` tail is bounded by
`4 N / √E0 * (∑_{D' ≤ 2N} tau(D')^K / D') * (∑_{a ≤ U} 1/a)^2`. -/
theorem convTailE_abs_le (U E0 N K : ℕ) (u : ℕ → ℝ) (hE0 : 1 ≤ E0) (hN : 1 ≤ N)
    (hb : ∀ D ∈ Icc 1 (2 * N), |u D| ≤ tau D ^ K)
    (hbd : ∀ e ∈ Icc (E0 + 1) (2 * N), tau e ^ K ≤ (e : ℝ) ^ ((1 : ℝ) / 2)) :
    |convTailE U E0 N u| ≤
      2 * (N : ℝ) * (2 / Real.sqrt E0) *
        (∑ D' ∈ Icc 1 (2 * N), tau D' ^ K / (D' : ℝ)) *
        (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 := by
  unfold convTailE
  rw [abs_neg]
  have hinner2 (D : ℕ) (hD : D ∈ Icc 1 (2 * N)) (e : ℕ) (he : e ∈ D.divisors) :
      |∑ a ∈ cols U D, (μ a : ℝ) *
          ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ)| ≤
        (2 * (N : ℝ) / ((D : ℝ) * (e : ℝ))) * (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    have dp : 0 < D := (mem_Icc.mp hD).1
    have ep : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 dp
    have hsub : cols U D ⊆ Icc 1 U := filter_subset _ _
    calc
      |∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ)|
          ≤ ∑ a ∈ cols U D,
              ∑ b ∈ cols U D, 2 * (N : ℝ) / ((D * e * (a * b) : ℕ) : ℝ) := by
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro a ha
            rw [abs_mul]
            apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound a)).trans
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro b hb
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (hits N (D * e * (a * b))).card)]
            apply (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) _) (mu_bound b)).trans
            have hap : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
            have hbp : 0 < b := (mem_Icc.mp (mem_filter.mp hb).1).1
            exact hits_le N (D * e * (a * b)) (Nat.mul_pos (Nat.mul_pos dp ep) (Nat.mul_pos hap hbp))
      _ ≤ ∑ a ∈ cols U D, ∑ b ∈ Icc 1 U, 2 * (N : ℝ) / ((D * e * (a * b) : ℕ) : ℝ) :=
            sum_le_sum fun a _ =>
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, 2 * (N : ℝ) / ((D * e * (a * b) : ℕ) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      _ = (2 * (N : ℝ) / ((D : ℝ) * (e : ℝ))) * (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 := by
            rw [pow_two, sum_mul_sum, mul_sum]
            apply sum_congr rfl; intro a _
            rw [mul_sum]
            apply sum_congr rfl; intro b _
            push_cast; ring
  set C0 : ℝ := 2 * (N : ℝ) * (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2
  have hC0 : 0 ≤ C0 := by unfold C0; positivity
  calc
    |∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with E0 < e, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ)|
        ≤ ∑ D ∈ Icc 1 (2 * N),
            ∑ e ∈ D.divisors with E0 < e,
              tau D ^ K * (C0 / ((D : ℝ) * (e : ℝ))) := by
          apply (abs_sum_le_sum_abs _ _).trans
          apply sum_le_sum; intro D hD
          rw [abs_mul, abs_mul]
          have huD : |u D| * |(μ D : ℝ)| ≤ tau D ^ K :=
            (mul_le_of_le_one_right (abs_nonneg _) (mu_bound D)).trans (hb D hD)
          apply (mul_le_mul huD
            ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => by
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound e)).trans
                (by
                  have h := hinner2 D hD e (mem_filter.mp he).1
                  exact h.trans_eq (by unfold C0; ring))))
            (abs_nonneg _) (by unfold tau; positivity)).trans_eq (mul_sum _ _ _)
    _ = C0 * ∑ e ∈ Icc (E0 + 1) (2 * N),
          ∑ D ∈ (Icc 1 (2 * N)).filter (e ∣ ·), tau D ^ K / ((D : ℝ) * (e : ℝ)) := by
          rw [mul_sum]
          have hswap : (∑ D ∈ Icc 1 (2 * N), ∑ e ∈ D.divisors with E0 < e,
                tau D ^ K * (C0 / ((D : ℝ) * (e : ℝ)))) =
              ∑ D ∈ Icc 1 (2 * N), ∑ e ∈ Icc (E0 + 1) (2 * N),
                if e ∣ D then tau D ^ K * (C0 / ((D : ℝ) * (e : ℝ))) else 0 := by
            apply sum_congr rfl; intro D hD
            have hDr := mem_Icc.mp hD
            rw [← sum_filter]
            apply sum_congr _ (fun _ _ => rfl)
            ext e
            simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            constructor
            · rintro ⟨⟨hdv, _⟩, hgt⟩
              exact ⟨⟨by omega, (Nat.le_of_dvd hDr.1 hdv).trans hDr.2⟩, hdv⟩
            · rintro ⟨⟨hgt, _⟩, hdv⟩
              exact ⟨⟨hdv, by omega⟩, by omega⟩
          rw [hswap, sum_comm]
          apply sum_congr rfl; intro e _
          rw [← sum_filter, mul_sum]
          apply sum_congr rfl; intro D _; ring
    _ ≤ C0 * ∑ e ∈ Icc (E0 + 1) (2 * N),
          (tau e ^ K / ((e : ℝ) ^ 2)) * ∑ D' ∈ Icc 1 (2 * N), tau D' ^ K / (D' : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          apply sum_le_sum; intro e he
          have he_pos : 1 ≤ e := by have := (mem_Icc.mp he).1; omega
          have hbij : (∑ D ∈ (Icc 1 (2 * N)).filter (e ∣ ·), tau D ^ K / ((D : ℝ) * (e : ℝ))) =
              ∑ D' ∈ Icc 1 (2 * N / e), tau (e * D') ^ K / ((e * D' : ℕ) * (e : ℝ)) := by
            refine (sum_bij (fun D' _ => e * D') ?_ ?_ ?_ ?_).symm
            · intro D' hD'
              have hr := mem_Icc.mp hD'
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos he_pos hr.1,
                (Nat.le_div_iff_mul_le he_pos).mp hr.2 |> fun t => by rwa [mul_comm] at t⟩, dvd_mul_right e D'⟩
            · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left he_pos h
            · intro D hD
              have hm := mem_filter.mp hD
              obtain ⟨D', rfl⟩ := hm.2
              have hDr := mem_Icc.mp hm.1
              exact ⟨D', mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hDr.1,
                (Nat.le_div_iff_mul_le he_pos).mpr (by rw [mul_comm]; exact hDr.2)⟩, rfl⟩
            · intro _ _; rfl
          rw [hbij, mul_sum]
          calc
            ∑ D' ∈ Icc 1 (2 * N / e), tau (e * D') ^ K / ((e * D' : ℕ) * (e : ℝ))
                ≤ ∑ D' ∈ Icc 1 (2 * N / e),
                    (tau e ^ K / (e : ℝ) ^ 2) * (tau D' ^ K / (D' : ℝ)) := by
                  apply sum_le_sum; intro D' _
                  have htm : tau (e * D') ≤ tau e * tau D' := by
                    have hsub_d : (e * D').divisors ⊆ (e.divisors ×ˢ D'.divisors).image (fun p => p.1 * p.2) := by
                      intro c hc
                      have hcd : c ∣ e * D' := (Nat.mem_divisors.mp hc).1
                      have he0 : e ≠ 0 := fun hz => (Nat.mem_divisors.mp hc).2 (by simp [hz])
                      have hD'0 : D' ≠ 0 := fun hz => (Nat.mem_divisors.mp hc).2 (by simp [hz])
                      set g := c.gcd e
                      have hgd : g ∣ e := Nat.gcd_dvd_right c e
                      have hgc : g ∣ c := Nat.gcd_dvd_left c e
                      have hgp : 0 < g := Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero he0)
                      have hqd : c / g ∣ D' := by
                        have hco_g : (c / g).Coprime (e / g) := Nat.coprime_div_gcd_div_gcd hgp
                        have hd_mul : (c / g) ∣ (e / g) * D' := by
                          have h1 : g * (c / g) ∣ g * ((e / g) * D') := by
                            rwa [Nat.mul_div_cancel' hgc, ← mul_assoc, Nat.mul_div_cancel' hgd]
                          exact (Nat.mul_dvd_mul_iff_left hgp).mp h1
                        exact hco_g.dvd_of_dvd_mul_left hd_mul
                      exact mem_image.mpr ⟨(g, c / g), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hgd, he0⟩,
                        Nat.mem_divisors.mpr ⟨hqd, hD'0⟩⟩, Nat.mul_div_cancel' hgc⟩
                    have hcard : (e * D').divisors.card ≤ e.divisors.card * D'.divisors.card := by
                      calc
                        (e * D').divisors.card ≤ ((e.divisors ×ˢ D'.divisors).image (fun p => p.1 * p.2)).card := card_le_card hsub_d
                        _ ≤ (e.divisors ×ˢ D'.divisors).card := card_image_le
                        _ = e.divisors.card * D'.divisors.card := card_product _ _
                    unfold tau; exact_mod_cast hcard
                  have htk : tau (e * D') ^ K ≤ tau e ^ K * tau D' ^ K := by
                    rw [← mul_pow]
                    exact pow_le_pow_left₀ (by unfold tau; positivity) htm K
                  have hden : ((e * D' : ℕ) : ℝ) * (e : ℝ) = (e : ℝ) ^ 2 * (D' : ℝ) := by
                    push_cast; ring
                  rw [hden]
                  exact (div_le_div_of_nonneg_right htk (by positivity)).trans_eq (by ring)
            _ ≤ ∑ D' ∈ Icc 1 (2 * N),
                  (tau e ^ K / (e : ℝ) ^ 2) * (tau D' ^ K / (D' : ℝ)) :=
                sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
                  (fun _ _ _ => by unfold tau; positivity)
    _ = C0 * (∑ e ∈ Icc (E0 + 1) (2 * N), tau e ^ K / (e : ℝ) ^ 2) *
          (∑ D' ∈ Icc 1 (2 * N), tau D' ^ K / (D' : ℝ)) := by
          rw [← sum_mul]; ring
    _ ≤ C0 * (2 / Real.sqrt E0) * (∑ D' ∈ Icc 1 (2 * N), tau D' ^ K / (D' : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by unfold tau; positivity)
          exact mul_le_mul_of_nonneg_left (tau_pow_inv_sq_tail_of_rpow hE0 hbd) hC0
    _ = 2 * (N : ℝ) * (2 / Real.sqrt E0) *
          (∑ D' ∈ Icc 1 (2 * N), tau D' ^ K / (D' : ℝ)) *
          (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 := by
          unfold C0; ring

/-- Quantitative `e > ⌊(log N)^{B'}⌋₊` tail negligibility with explicit exponent
`B' ≥ 2 * (B + 2 ^ (K + 1) + 4)`. -/
theorem convTailE_bound_log_cut (s : Predicates) {K B B' : ℕ} {w : ℕ → ℕ → ℝ}
    (hctrl : controlled w K) (hB' : 2 * (B + 2 ^ (K + 1) + 4) ≤ B')
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      |convTailE (actualCut s N).U ⌊log N ^ B'⌋₊ N (high w N)| * log N ^ B ≤ c * (N : ℝ) := by
  have hlog_top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hE0_top : Tendsto (fun N : ℕ => ⌊log N ^ B'⌋₊) atTop atTop := by
    have hB'p : 0 < B' := by have := Nat.one_le_pow (K + 1) 2 (by decide); omega
    have hp_top : Tendsto (fun N : ℕ => log N ^ B') atTop atTop := (tendsto_pow_atTop hB'p.ne').comp hlog_top
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hp_top.eventually_ge_atTop (M : ℝ))
    exact ⟨N0, fun N hN => Nat.le_floor (hN0 N hN)⟩
  obtain ⟨E_min, hE_min⟩ := eventually_atTop.mp (tau_pow_inv_sq_tail_eventual K)
  let u : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (Erdos287.Scheme15Pool.divisor_bound hu)
  let const_req : ℝ := max 4 (16 * (4 : ℝ) ^ (2 ^ (K + 1)) / c)
  filter_upwards [hctrl, eventually_ge_atTop (max 2 n0),
    hlog_top.eventually_ge_atTop const_req,
    hE0_top.eventually_ge_atTop (max 1 (max E_min n0))]
    with N hbd_w hN_ge hlog_ge hE0_ge
  have hN1 : 1 ≤ N := by have := le_trans (le_max_left _ _) hN_ge; omega
  change const_req ≤ log N at hlog_ge
  have hl4 : 4 ≤ log N := le_trans (le_max_left _ _) hlog_ge
  have hlc : 16 * (4 : ℝ) ^ (2 ^ (K + 1)) / c ≤ log N := le_trans (le_max_right _ _) hlog_ge
  have hlp : 0 < log N := by linarith
  set E0 := ⌊log N ^ B'⌋₊
  have hE0_1 : 1 ≤ E0 := le_trans (le_max_left _ _) hE0_ge
  have hE0_n0 : n0 ≤ E0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hE0_ge
  have htau_bd : ∀ e ∈ Icc (E0 + 1) (2 * N), tau e ^ K ≤ (e : ℝ) ^ ((1 : ℝ) / 2) := by
    intro e he
    have he_ge : E0 ≤ e := by have := (mem_Icc.mp he).1; omega
    have hf := hn0 e (hE0_n0.trans he_ge) e le_rfl
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e by omega)
    calc
      tau e ^ K ≤ ((e : ℝ) ^ u) ^ K := pow_le_pow_left₀ (show 0 ≤ tau e by unfold tau; positivity) hf K
      _ = (e : ℝ) ^ (u * (K : ℝ)) := by rw [← rpow_mul_natCast (by linarith)]
      _ ≤ (e : ℝ) ^ ((1 : ℝ) / 2) := by
            apply rpow_le_rpow_of_exponent_le he1
            unfold u
            rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
  have hhigh_bd : ∀ D ∈ Icc 1 (2 * N), |high w N D| ≤ tau D ^ K := by
    intro D hD
    unfold high
    split_ifs
    · exact hbd_w D hD
    · rw [abs_zero]; unfold tau; positivity
  have hmain := convTailE_abs_le (actualCut s N).U E0 N K (high w N) hE0_1 hN1 hhigh_bd htau_bd
  -- Bound the divisor harmonic sum: `≤ (2 * log (2N))^(2^(K+1)) ≤ (4 * log N)^(2^(K+1))`
  have hlog2N : log (↑(2 * N : ℕ) : ℝ) ≤ 2 * log N := by
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hlog2N_1 : 1 ≤ log (↑(2 * N : ℕ) : ℝ) :=
    (show (1 : ℝ) ≤ log N by linarith).trans
      (log_le_log (by positivity) (by exact_mod_cast (show N ≤ 2 * N by omega)))
  have hDsum : (∑ D' ∈ Icc 1 (2 * N), tau D' ^ K / (D' : ℝ)) ≤
      (4 : ℝ) ^ (2 ^ (K + 1)) * log N ^ (2 ^ (K + 1)) := by
    have hh := harmonic_bound K (show 0 < 2 * N by omega) hlog2N_1
    have hpow1 : (2 * log (↑(2 * N : ℕ) : ℝ)) ^ (2 ^ K) ≤ (2 * log (↑(2 * N : ℕ) : ℝ)) ^ (2 ^ (K + 1)) :=
      pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) (Nat.le_succ K))
    have hpow : (2 * log (↑(2 * N : ℕ) : ℝ)) ^ (2 ^ (K + 1)) ≤ (4 * log N) ^ (2 ^ (K + 1)) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    exact hh.trans ((hpow1.trans hpow).trans_eq (mul_pow 4 (log N) _))
  -- Bound the `(∑_{a ≤ U} 1/a)^2` factor: `U ≤ 2N` so `1 + log U ≤ 3 * log N`
  have hU_le : (actualCut s N).U ≤ 2 * N := by
    change cutU N ≤ 2 * N
    unfold cutU
    apply Nat.floor_le_of_le
    exact (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ 2 * N by omega)) (by norm_num : (1 : ℝ) / 10000 ≤ 1)).trans_eq
      (by rw [rpow_one]; push_cast; rfl)
  have hH_U : (∑ a ∈ Icc 1 (actualCut s N).U, (1 : ℝ) / (a : ℝ)) ^ 2 ≤ 4 * log N ^ 2 := by
    by_cases hU0 : (actualCut s N).U = 0
    · simp [hU0]; positivity
    have hU1 : 1 ≤ (actualCut s N).U := Nat.pos_of_ne_zero hU0
    have h1 := harmonic_sum_le_one_add_log hU1
    have hlogU : log ((actualCut s N).U : ℝ) ≤ log (↑(2 * N : ℕ) : ℝ) :=
      log_le_log (by exact_mod_cast hU1) (by exact_mod_cast hU_le)
    have h2 : 1 + log ((actualCut s N).U : ℝ) ≤ 2 * log N := by
      have : log (↑(2 * N : ℕ) : ℝ) ≤ log N + 1 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
        linarith [Real.log_two_lt_d9]
      linarith
    have hnn : 0 ≤ ∑ a ∈ Icc 1 (actualCut s N).U, (1 : ℝ) / (a : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    calc
      (∑ a ∈ Icc 1 (actualCut s N).U, (1 : ℝ) / (a : ℝ)) ^ 2
          ≤ (2 * log N) ^ 2 := pow_le_pow_left₀ hnn (h1.trans h2) 2
      _ = 4 * log N ^ 2 := by ring
  -- Lower bound `√E0`: since `E0 = ⌊log N ^ B'⌋₊ ≥ (1/2) * log N ^ B'`, `√E0 ≥ log N ^ (B + 2^(K+1) + 3)`
  have hE0_half : log N ^ B' / 2 ≤ (E0 : ℝ) := by
    have hfl : log N ^ B' - 1 ≤ (E0 : ℝ) := by linarith [Nat.lt_floor_add_one (log N ^ B')]
    have h2 : (2 : ℝ) ≤ log N ^ B' := by
      calc
        (2 : ℝ) ≤ log N := by linarith
        _ = log N ^ 1 := (pow_one _).symm
        _ ≤ log N ^ B' := pow_le_pow_right₀ (by linarith) (show 1 ≤ B' by have := Nat.one_le_pow (K + 1) 2 (by decide); omega)
    linarith
  have hsqrt_ge : log N ^ (B + 2 ^ (K + 1) + 3) ≤ Real.sqrt E0 := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    have hsq : (log N ^ (B + 2 ^ (K + 1) + 3)) ^ 2 = log N ^ (2 * (B + 2 ^ (K + 1) + 3)) := by
      rw [← pow_mul]; ring_nf
    rw [hsq]
    have hgap : 2 * log N ^ (2 * (B + 2 ^ (K + 1) + 3)) ≤ log N ^ B' := by
      calc
        2 * log N ^ (2 * (B + 2 ^ (K + 1) + 3))
            ≤ log N ^ 2 * log N ^ (2 * (B + 2 ^ (K + 1) + 3)) := by
              apply mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = log N ^ (2 * (B + 2 ^ (K + 1) + 4)) := by rw [← pow_add]; ring_nf
        _ ≤ log N ^ B' := pow_le_pow_right₀ (by linarith) hB'
    linarith
  have hinv_sqrt : 2 / Real.sqrt E0 ≤ 2 / log N ^ (B + 2 ^ (K + 1) + 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
  have hcomb : |convTailE (actualCut s N).U E0 N (high w N)| ≤
      16 * (4 : ℝ) ^ (2 ^ (K + 1)) * (N : ℝ) / log N ^ (B + 1) := by
    calc
      |convTailE (actualCut s N).U E0 N (high w N)|
          ≤ 2 * (N : ℝ) * (2 / log N ^ (B + 2 ^ (K + 1) + 3)) *
              ((4 : ℝ) ^ (2 ^ (K + 1)) * log N ^ (2 ^ (K + 1))) *
              (4 * log N ^ 2) := by
            apply hmain.trans
            apply mul_le_mul _ hH_U (by positivity) (by positivity)
            apply mul_le_mul _ hDsum (sum_nonneg fun _ _ => by unfold tau; positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
      _ = 16 * (4 : ℝ) ^ (2 ^ (K + 1)) * (N : ℝ) / log N ^ (B + 1) := by
            have hpow_eq : log N ^ (B + 2 ^ (K + 1) + 3) =
                log N ^ (B + 1) * log N ^ (2 ^ (K + 1)) * log N ^ 2 := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpow_eq]
            field_simp
            ring
  have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hlp.le B)
  apply hmul.trans
  rw [pow_succ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hkey := (div_le_iff₀ hc).mp hlc
  have hkey2 : 16 * (4 : ℝ) ^ (2 ^ (K + 1)) * ((N : ℝ) * log N ^ B) ≤
      (log N * c) * ((N : ℝ) * log N ^ B) :=
    mul_le_mul_of_nonneg_right hkey (by positivity)
  have : 16 * (4 : ℝ) ^ (2 ^ (K + 1)) * (N : ℝ) * log N ^ B ≤
      c * (N : ℝ) * (log N ^ B * log N) := by linarith
  exact this

/-! ## Section 3: `η`-parameterization of `actual_low_typeI` (`0.4994 → 1/2 - δ`) -/

def bvTheta (η : ℝ) : ℝ := 1 / 2 - η / 2
def rangeBVEta (η : ℝ) (N : ℕ) := Icc 1 ⌊(N : ℝ) ^ (1 / 2 - η)⌋₊
def totalBVEta (η : ℝ) (N : ℕ) := ∑ m ∈ rangeBVEta η N, discrepancy N m
def farEta (η : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 2 - 3 * η)
def smallEEta (η : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (η / 2)
def maxUEta (η : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (3 * η / 2)
def cutUEta (η : ℝ) (N : ℕ) : ℕ := ⌊(2 * (N : ℝ)) ^ η⌋₊
def ceilingDEta (η : ℝ) (N : ℕ) : ℝ := (2 * (N : ℝ)) ^ (1 / 2 - 6 * η)

def actualCutEta (η : ℝ) (s : Predicates) (N : ℕ) : Cut where
  U := cutUEta η N
  W := 2 * (2 * (N : ℝ)) ^ (1 / 2 - 4 * η)
  S := (2 * (N : ℝ)) ^ (1 / 2 + 4 * η)
  shell := s N

theorem ceilingExp_of_delta (δ : ℝ) : 1 / 2 - 6 * (δ / 6) = 1 / 2 - δ := by ring

/-- At `η = 1 / 10000`, `η`-parameters recover `Scheme19Actual` identically. -/
theorem eta_matches_s19 (s : Predicates) (N : ℕ) :
    cutUEta (1 / 10000) N = cutU N ∧
    ceilingDEta (1 / 10000) N = ceilingD N ∧
    rangeBVEta (1 / 10000) N = rangeBV N ∧
    actualCutEta (1 / 10000) s N = actualCut s N := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold ceilingDEta ceilingD; norm_num
  · unfold rangeBVEta rangeBV; norm_num
  · unfold actualCutEta actualCut cutUEta cutU; norm_num

/-- For EVERY `η ∈ (0, 1/2)`, `totalBVEta η` is negligible using ONLY the
existing `Erdos287GapTheory.primeCountingBV` theorem (zero new assumptions). -/
theorem small_discrepancy_negligible_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    negligible (totalBVEta η) := by
  intro B c cp
  have hθ_lt : bvTheta η < 1 / 2 := by unfold bvTheta; linarith
  have hθ_nn : 0 ≤ bvTheta η := by unfold bvTheta; linarith
  obtain ⟨C, _, est⟩ := Erdos287GapTheory.primeCountingBV (bvTheta η) hθ_lt
    (↑(B + 1 : ℕ)) (by positivity)
  have lim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 8, lim.eventually_ge_atTop 1,
    lim.eventually_ge_atTop (2 * log 3),
    lim.eventually_ge_atTop ((C + C * 2 ^ (B + 1)) / c),
    eventual_power_compare (x := 1 / 2 - η) (y := bvTheta η) (C := 3 ^ bvTheta η)
      (by unfold bvTheta; linarith)]
    with N hn hl hlog hbig hcut
  change 1 ≤ log N at hl
  change 2 * log 3 ≤ log N at hlog
  change (C + C * 2 ^ (B + 1)) / c ≤ log N at hbig
  have h : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : N ≤ N / 2 * 3)
  have lo : (N : ℝ) ^ (1 / 2 - η) ≤ ((N / 2 : ℕ) : ℝ) ^ bvTheta η := by
    apply le_trans _ (rpow_le_rpow (by positivity) h hθ_nn)
    rw [div_rpow (by positivity) (by norm_num), le_div_iff₀ (by positivity), mul_comm]
    exact hcut
  have gl : log N / 2 ≤ log ((N / 2 : ℕ) : ℝ) := by
    apply le_trans _ (log_le_log (by positivity) h)
    rw [log_div (by positivity) (by norm_num)]
    linarith
  have aux (x : ℕ) (xp : 2 < x) (l : (N : ℝ) ^ (1 / 2 - η) ≤ (x : ℝ) ^ bvTheta η) :
      ∑ m ∈ rangeBVEta η N, ElliottHalberstamConjecture.E x m ≤ C * x / log x ^ (B + 1) := by
    have z := est x xp
    rw [rpow_natCast] at z
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono l))
      (fun i hi _ => actual_E_nonneg _ _ (mem_Icc.mp hi).1)).trans z
  have a := aux N (by omega) (lo.trans (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (Nat.div_le_self N 2)) hθ_nn))
  have b := aux (N / 2) (by omega) lo
  have lp : 0 < log N := by linarith
  have s : C * ((N / 2 : ℕ) : ℝ) / log ((N / 2 : ℕ) : ℝ) ^ (B + 1) ≤
      C * 2 ^ (B + 1) * N / log N ^ (B + 1) := by
    calc
      C * ((N / 2 : ℕ) : ℝ) / log ((N / 2 : ℕ) : ℝ) ^ (B + 1)
          ≤ C * N / (log N / 2) ^ (B + 1) := by gcongr; exact Nat.div_le_self _ _
      _ = C * 2 ^ (B + 1) * N / log N ^ (B + 1) := by rw [div_pow]; field_simp
  have e : totalBVEta η N ≤ C * N / log N ^ (B + 1) + C * 2 ^ (B + 1) * N / log N ^ (B + 1) :=
    (sum_le_sum (s := rangeBVEta η N) (fun i hi => dyadic_discrepancy N i (mem_Icc.mp hi).1)).trans
      (by rw [sum_add_distrib]; exact add_le_add a (b.trans s))
  rw [abs_of_nonneg (show 0 ≤ totalBVEta η N from sum_nonneg fun m _ => disc_pos _ _)]
  apply (mul_le_mul_of_nonneg_right e (pow_nonneg lp.le _)).trans
  rw [← add_div, pow_succ, div_mul_eq_mul_div]
  have p := (div_le_iff₀ cp).mp hbig
  have l := mul_le_mul_of_nonneg_right p (pow_nonneg lp.le B)
  field_simp
  rw [pow_succ] at l ⊢
  linarith

theorem cover_eta (η : ℝ) {N t a e : ℕ} (hN : 1 ≤ N)
    (ht : 0 < t) (htf : (t : ℝ) ≤ farEta η N)
    (he : 0 < e) (hee : (e : ℝ) ≤ smallEEta η N)
    (ha : 0 < a) (haa : (a : ℝ) ≤ maxUEta η N) :
    t * e * a ∈ rangeBVEta η N := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  apply mem_Icc.mpr
  refine ⟨Nat.mul_pos (Nat.mul_pos ht he) ha, Nat.le_floor ?_⟩
  push_cast
  apply (mul_le_mul (mul_le_mul htf hee (by positivity) (by unfold farEta; positivity))
    haa (by positivity) (by unfold farEta smallEEta; positivity)).trans_eq
  unfold farEta smallEEta maxUEta
  rw [← rpow_add hNp, ← rpow_add hNp]
  congr 1; ring

theorem far_square_eta {η : ℝ} (hη : 0 < η) {N t : ℕ} (hN : 1 ≤ N)
    (ht : (t : ℝ) ≤ farEta η N) : t * t ≤ N := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : ((t * t : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - 6 * η) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul ht ht (by positivity) (by unfold farEta; positivity)).trans_eq
      (by unfold farEta; rw [← rpow_add hNp]; congr 1; ring)
  exact Nat.cast_le.mp (h1.trans ((rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) (by linarith)).trans_eq (rpow_one _)))

theorem typeI_level_eta {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ceilingDEta η N * (cutUEta η N : ℝ) ≤ farEta η N := by
  filter_upwards [eventual_power_compare (C := (2 : ℝ) ^ ((1 / 2 - 6 * η) + η))
    (show (1 / 2 - 6 * η) + η < 1 / 2 - 3 * η by linarith), eventually_gt_atTop 0]
    with N hn np
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ (2 * (N : ℝ)) ^ η))
    (show 0 ≤ ceilingDEta η N by unfold ceilingDEta; positivity))
  unfold ceilingDEta farEta
  rw [← rpow_add (by positivity), mul_rpow (by norm_num) (by positivity)]
  exact hn

theorem small_level_eta {η : ℝ} (hη : 0 < η) (s : Predicates) :
    ∀ᶠ N : ℕ in atTop, (actualCutEta η s N).W ≤ farEta η N := by
  filter_upwards [eventual_power_compare (C := (2 : ℝ) * (2 : ℝ) ^ (1 / 2 - 4 * η))
    (show 1 / 2 - 4 * η < 1 / 2 - 3 * η by linarith)] with N hn
  unfold actualCutEta farEta
  dsimp only
  rw [mul_rpow (by norm_num) (by positivity), ← mul_assoc]
  exact hn

theorem actual_tail_zero_eta (η : ℝ) (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) :
    term (actualCutEta η s) w longTail N = 0 := by
  apply sum_eq_zero; intro q hq
  obtain ⟨_, up⟩ := companion_range hq
  have mp : 0 < companion q := by have := (mem_filter.mp hq).2.pos; unfold companion; omega
  have ws : (2 : ℝ) * N ≤ (actualCutEta η s N).W * (actualCutEta η s N).S := by
    have np : 0 < N := by omega
    unfold actualCutEta; dsimp only
    rw [mul_assoc, ← rpow_add (by positivity),
      show (1 / 2 - 4 * η) + (1 / 2 + 4 * η) = 1 by ring, rpow_one]
    linarith
  unfold applyRow
  apply sum_eq_zero; intro D hd
  rw [tail_empty _ up.le (by unfold actualCutEta; dsimp only; positivity)
    (by unfold actualCutEta; dsimp only; positivity) ws (Nat.mem_divisors.mp hd).1]
  simp

/-- Exact finite-scale degeneracy: `cutUEta η N = 1` whenever `2 * N < 2 ^ (1 / η)`,
i.e., `N < 2 ^ (1 / η - 1)` (for `η = 10^{-4}`, `N < 2^{9999} ≈ 9.97 × 10^{3009}`). -/
theorem cutUEta_eq_one_of_lt_pow {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : (2 * (N : ℝ)) < (2 : ℝ) ^ (1 / η)) :
    cutUEta η N = 1 := by
  unfold cutUEta
  apply Nat.floor_eq_iff (by positivity : 0 ≤ (2 * (N : ℝ)) ^ η) |>.mpr
  constructor
  · rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) hη.le
  · have hlt : ((2 * (N : ℝ)) ^ η) < ((2 : ℝ) ^ (1 / η)) ^ η :=
      rpow_lt_rpow (by positivity) hsmall hη
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne', rpow_one] at hlt
    exact_mod_cast hlt

/-- Combined `δ`-parameterization theorem: for ANY `δ ∈ (0, 1/2)`, setting `η = δ / 6`
reaches the low Type I cutoff `1 / 2 - δ` using ONLY `primeCountingBV`. -/
theorem low_typeI_level_at_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (s : Predicates) :
    negligible (totalBVEta (δ / 6)) ∧
    (∀ᶠ N : ℕ in atTop, ceilingDEta (δ / 6) N * (cutUEta (δ / 6) N : ℝ) ≤ farEta (δ / 6) N) ∧
    (∀ᶠ N : ℕ in atTop, (actualCutEta (δ / 6) s N).W ≤ farEta (δ / 6) N) ∧
    (1 / 2 - 6 * (δ / 6) = 1 / 2 - δ) :=
  ⟨small_discrepancy_negligible_eta (by linarith) (by linarith),
   typeI_level_eta (by linarith),
   small_level_eta (by linarith) s,
   ceilingExp_of_delta δ⟩

/-! ## Section 4: Well-factorable weights, `wellFactorable_mul_moebius`, and conditional bridge -/

/-- Pointwise multiplication by Möbius: `n ↦ f(n) * μ(n)`. -/
def mulMoebius (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * (μ n : ℝ), by simp⟩

/-- Coprime shifted factor `r ↦ if d.Coprime r then α (d * r) else 0`. -/
def shiftCoprime (d : ℕ) (α : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun r => if d.Coprime r then α (d * r) else 0, by simp⟩

/-- Restriction to integers coprime to `r`. -/
def restrictCoprime (r : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime r then f n else 0, by simp⟩

/-- View a sequence `u : ℕ → ℝ` as an arithmetic function vanishing at `0`. -/
def toArith (u : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else u n, by simp⟩

/-- Full well-factorability implies Scheme 9 squarefree well-factorability. -/
theorem full_to_scheme9_wf {Q : ℝ} {f : ArithmeticFunction ℝ}
    (h : EbadiDiv.FullWellFactorable Q f) : Scheme9.WellFactorable Q f := by
  intro R S hR hS heq
  obtain ⟨a, b, ha, hb, ba, bb, hab⟩ := h R S hR hS heq
  exact ⟨a, b, ha, hb, ba, bb, fun n _ => by rw [hab]⟩

/-- Restricting a well-factorable weight to `(n, r) = 1` preserves `WellFactorable`. -/
theorem wellFactorable_restrictCoprime {Q : ℝ} {f : ArithmeticFunction ℝ} (r : ℕ)
    (h : Scheme9.WellFactorable Q f) :
    Scheme9.WellFactorable Q (restrictCoprime r f) := by
  intro R S hR hS heq
  obtain ⟨a, b, ha, hb, ba, bb, hab⟩ := h R S hR hS heq
  refine ⟨restrictCoprime r a, restrictCoprime r b, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    apply ha n
    intro hz; apply hn; unfold restrictCoprime; simp [hz]
  · intro n hn
    apply hb n
    intro hz; apply hn; unfold restrictCoprime; simp [hz]
  · intro n
    change ‖if n.Coprime r then a n else 0‖ ≤ 1
    split_ifs
    · exact ba n
    · simp
  · intro n
    change ‖if n.Coprime r then b n else 0‖ ≤ 1
    split_ifs
    · exact bb n
    · simp
  · intro n hn
    change (if n.Coprime r then f n else 0) =
      ∑ x ∈ n.divisorsAntidiagonal,
        (if x.1.Coprime r then a x.1 else 0) * (if x.2.Coprime r then b x.2 else 0)
    by_cases hco : n.Coprime r
    · rw [if_pos hco, hab n hn, ArithmeticFunction.mul_apply]
      apply sum_congr rfl; intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hpair := Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hco)
      rw [if_pos hpair.1, if_pos hpair.2]
    · rw [if_neg hco]
      symm
      apply sum_eq_zero; intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      by_cases h1 : x.1.Coprime r
      · have h2 : ¬x.2.Coprime r := fun h2 => hco (hmul ▸ h1.mul_left h2)
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- On squarefree arguments, multiplying by `μ` preserves `Scheme9.WellFactorable`. -/
theorem wellFactorable_mul_moebius_squarefree {Q : ℝ} {f : ArithmeticFunction ℝ}
    (h : Scheme9.WellFactorable Q f) :
    Scheme9.WellFactorable Q (mulMoebius f) := by
  intro R S hR hS heq
  obtain ⟨a, b, ha, hb, ba, bb, hab⟩ := h R S hR hS heq
  refine ⟨mulMoebius a, mulMoebius b, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; apply ha n; intro hz; apply hn; change a n * (μ n : ℝ) = 0; simp [hz]
  · intro n hn; apply hb n; intro hz; apply hn; change b n * (μ n : ℝ) = 0; simp [hz]
  · intro n
    change |a n * (μ n : ℝ)| ≤ 1
    rw [abs_mul]
    have hba : |a n| ≤ 1 := by simpa [Real.norm_eq_abs] using ba n
    exact (mul_le_of_le_one_right (abs_nonneg _) (mu_bound n)).trans hba
  · intro n
    change |b n * (μ n : ℝ)| ≤ 1
    rw [abs_mul]
    have hbb : |b n| ≤ 1 := by simpa [Real.norm_eq_abs] using bb n
    exact (mul_le_of_le_one_right (abs_nonneg _) (mu_bound n)).trans hbb
  · intro n hn
    change f n * (μ n : ℝ) =
      ∑ x ∈ n.divisorsAntidiagonal, (a x.1 * (μ x.1 : ℝ)) * (b x.2 * (μ x.2 : ℝ))
    rw [hab n hn, ArithmeticFunction.mul_apply, sum_mul]
    apply sum_congr rfl; intro x hx
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hco : x.1.Coprime x.2 := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hn)
    have hmu : (μ n : ℝ) = (μ x.1 : ℝ) * (μ x.2 : ℝ) := by
      rw [← hmul, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco]
    rw [hmu]; ring

/-- Support shrinkage of `mulMoebius (shiftCoprime d α)` to `[1, Q / d]`. -/
theorem supported_shiftCoprime_mulMoebius {Q : ℝ} {d : ℕ} {α : ArithmeticFunction ℝ}
    (hd : 1 ≤ d) (hα : Scheme9.Supported Q α) :
    Scheme9.Supported (Q / (d : ℝ)) (mulMoebius (shiftCoprime d α)) := by
  intro r hr
  have hne : α (d * r) ≠ 0 := by
    intro hz; apply hr
    change (if d.Coprime r then α (d * r) else 0) * (μ r : ℝ) = 0
    simp [hz]
  have hle : ((d * r : ℕ) : ℝ) ≤ Q := hα (d * r) hne
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Nat.cast_mul] at hle
  exact (le_div_iff₀' hdp).mpr hle

/-- Uniform coefficient bound `OneBounded` on `mulMoebius (shiftCoprime d α)`. -/
theorem oneBounded_shiftCoprime_mulMoebius {d : ℕ} {α : ArithmeticFunction ℝ}
    (hα : Scheme9.OneBounded α) :
    Scheme9.OneBounded (mulMoebius (shiftCoprime d α)) := by
  intro r
  change |(if d.Coprime r then α (d * r) else 0) * (μ r : ℝ)| ≤ 1
  rw [abs_mul]
  have h1 : |if d.Coprime r then α (d * r) else 0| ≤ 1 := by
    split_ifs
    · simpa [Real.norm_eq_abs] using hα (d * r)
    · norm_num
  exact (mul_le_of_le_one_right (abs_nonneg _) (mu_bound r)).trans h1

/-- Exact Möbius identity for arbitrary positive `r, s` (handling `gcd(r, s) > 1`). -/
theorem moebius_mul_eq_sum_gcd (r s : ℕ) (hr : 0 < r) (_hs : 0 < s) :
    (μ (r * s) : ℝ) =
      (μ r : ℝ) * (μ s : ℝ) * ∑ d ∈ (r.gcd s).divisors, (μ d : ℝ) := by
  have hsum : (∑ d ∈ (r.gcd s).divisors, (μ d : ℝ)) = if r.Coprime s then 1 else 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    simp only [Nat.Coprime, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero]
  rw [hsum]
  by_cases hco : r.Coprime s
  · rw [if_pos hco, mul_one, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco]
  · rw [if_neg hco, mul_zero]
    have hg : 1 < r.gcd s := by
      have hp : 0 < r.gcd s := Nat.gcd_pos_of_pos_left s hr
      have hne : r.gcd s ≠ 1 := hco
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg.ne'
    have hp2 : p * p ∣ r * s :=
      mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left r s)) (hpd.trans (Nat.gcd_dvd_right r s))
    have hnsq : ¬Squarefree (r * s) := fun hsq => hp.not_isUnit (hsq p hp2)
    simp [moebius_eq_zero_of_not_squarefree hnsq]

/-- Exact all-`n` Möbius-inversion identity for `(α * β) · μ`:
handles arbitrary non-squarefree `n` and overlapping factors `gcd(r, s) > 1`. -/
theorem mul_moebius_eq_sum_d (α β : ArithmeticFunction ℝ) (n : ℕ) :
    ((α * β) n) * (μ n : ℝ) =
      ∑ d ∈ n.divisors with d ^ 2 ∣ n,
        (μ d : ℝ) *
          ((mulMoebius (shiftCoprime d α) * mulMoebius (shiftCoprime d β)) (n / d ^ 2)) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hnp : 0 < n := Nat.pos_of_ne_zero hn0
  rw [ArithmeticFunction.mul_apply, sum_mul]
  calc
    ∑ x ∈ n.divisorsAntidiagonal, α x.1 * β x.2 * (μ n : ℝ)
        = ∑ x ∈ n.divisorsAntidiagonal,
            ∑ d ∈ n.divisors with d ^ 2 ∣ n,
              if d ∣ x.1 ∧ d ∣ x.2 then
                (μ d : ℝ) * (α x.1 * (μ x.1 : ℝ)) * (β x.2 * (μ x.2 : ℝ))
              else 0 := by
          apply sum_congr rfl; intro x hx
          have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have h1p : 0 < x.1 := Nat.pos_of_mul_pos_right (hmul.symm ▸ hnp)
          have h2p : 0 < x.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ hnp)
          rw [← hmul, moebius_mul_eq_sum_gcd x.1 x.2 h1p h2p, hmul]
          rw [← sum_filter]
          have hfilt_eq : (n.divisors.filter (fun d => d ^ 2 ∣ n)).filter
              (fun d => d ∣ x.1 ∧ d ∣ x.2) = (x.1.gcd x.2).divisors := by
            ext d
            simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨_, hdx1, hdx2⟩
              exact ⟨⟨hdx1, hdx2⟩, (Nat.gcd_pos_of_pos_left x.2 h1p).ne'⟩
            · rintro ⟨⟨hdx1, hdx2⟩, _⟩
              have hd2 : d ^ 2 ∣ n := by
                rw [← hmul, pow_two]; exact mul_dvd_mul hdx1 hdx2
              exact ⟨⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hd2, hn0⟩, hd2⟩, hdx1, hdx2⟩
          rw [hfilt_eq]
          simp only [mul_sum]
          apply sum_congr rfl; intro d _; ring
    _ = ∑ d ∈ n.divisors with d ^ 2 ∣ n,
          ∑ x ∈ n.divisorsAntidiagonal with d ∣ x.1 ∧ d ∣ x.2,
            (μ d : ℝ) * (α x.1 * (μ x.1 : ℝ)) * (β x.2 * (μ x.2 : ℝ)) := by
          rw [sum_comm]
          apply sum_congr rfl; intro d _
          rw [sum_filter]
    _ = ∑ d ∈ n.divisors with d ^ 2 ∣ n,
          (μ d : ℝ) *
            ((mulMoebius (shiftCoprime d α) * mulMoebius (shiftCoprime d β)) (n / d ^ 2)) := by
          apply sum_congr rfl; intro d hd
          have hd2 : d ^ 2 ∣ n := (mem_filter.mp hd).2
          have hdp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hnp
          have hmp : 0 < n / d ^ 2 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd2) hnp
          by_cases hsqd : Squarefree d
          · have hmud2 : (μ d : ℝ) * (μ d : ℝ) = 1 := by
              rw [← Int.cast_mul]
              exact_mod_cast (by
                have h := moebius_ne_zero_iff_squarefree.mpr hsqd
                have h1 : μ d = 1 ∨ μ d = -1 := by
                  have hle := abs_le.mp (abs_moebius_le_one (n := d))
                  omega
                rcases h1 with h1 | h1 <;> simp [h1] : μ d * μ d = 1)
            rw [ArithmeticFunction.mul_apply, mul_sum]
            refine (sum_bij (fun y _ => (d * y.1, d * y.2)) ?_ ?_ ?_ ?_).symm
            · intro y hy
              have hym : y.1 * y.2 = n / d ^ 2 := (Nat.mem_divisorsAntidiagonal.mp hy).1
              have hprod : (d * y.1) * (d * y.2) = n := by
                calc
                  (d * y.1) * (d * y.2) = d ^ 2 * (y.1 * y.2) := by ring
                  _ = d ^ 2 * (n / d ^ 2) := by rw [hym]
                  _ = n := Nat.mul_div_cancel' hd2
              exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, hn0⟩,
                dvd_mul_right d y.1, dvd_mul_right d y.2⟩
            · intro y1 _ y2 _ heq
              have h1 := Nat.eq_of_mul_eq_mul_left hdp (congrArg Prod.fst heq)
              have h2 := Nat.eq_of_mul_eq_mul_left hdp (congrArg Prod.snd heq)
              exact Prod.ext h1 h2
            · intro x hx
              have hxm := mem_filter.mp hx
              have hprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hxm.1).1
              obtain ⟨y1, hy1⟩ := hxm.2.1
              obtain ⟨y2, hy2⟩ := hxm.2.2
              have hmul_y : y1 * y2 = n / d ^ 2 := by
                apply Nat.eq_of_mul_eq_mul_left (pow_pos hdp 2)
                rw [Nat.mul_div_cancel' hd2]
                calc
                  d ^ 2 * (y1 * y2) = (d * y1) * (d * y2) := by ring
                  _ = x.1 * x.2 := by rw [← hy1, ← hy2]
                  _ = n := hprod
              exact ⟨(y1, y2), Nat.mem_divisorsAntidiagonal.mpr ⟨hmul_y, hmp.ne'⟩,
                Prod.ext hy1.symm hy2.symm⟩
            · intro y _
              change (μ d : ℝ) *
                  (((if d.Coprime y.1 then α (d * y.1) else 0) * (μ y.1 : ℝ)) *
                   ((if d.Coprime y.2 then β (d * y.2) else 0) * (μ y.2 : ℝ))) =
                (μ d : ℝ) * (α (d * y.1) * (μ (d * y.1) : ℝ)) * (β (d * y.2) * (μ (d * y.2) : ℝ))
              have hmu1 : (μ (d * y.1) : ℝ) = if d.Coprime y.1 then (μ d : ℝ) * (μ y.1 : ℝ) else 0 := by
                by_cases hco : d.Coprime y.1
                · rw [if_pos hco, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco]
                · rw [if_neg hco]
                  by_cases hy0 : y.1 = 0
                  · rw [hy0]; simp
                  have hg : 1 < d.gcd y.1 := by
                    have hp : 0 < d.gcd y.1 := Nat.gcd_pos_of_pos_left y.1 hdp
                    have hne : d.gcd y.1 ≠ 1 := hco
                    omega
                  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg.ne'
                  have hp2 : p * p ∣ d * y.1 :=
                    mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left d y.1))
                      (hpd.trans (Nat.gcd_dvd_right d y.1))
                  simp [moebius_eq_zero_of_not_squarefree (fun hsq => hp.not_isUnit (hsq p hp2))]
              have hmu2 : (μ (d * y.2) : ℝ) = if d.Coprime y.2 then (μ d : ℝ) * (μ y.2 : ℝ) else 0 := by
                by_cases hco : d.Coprime y.2
                · rw [if_pos hco, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco]
                · rw [if_neg hco]
                  by_cases hy0 : y.2 = 0
                  · rw [hy0]; simp
                  have hg : 1 < d.gcd y.2 := by
                    have hp : 0 < d.gcd y.2 := Nat.gcd_pos_of_pos_left y.2 hdp
                    have hne : d.gcd y.2 ≠ 1 := hco
                    omega
                  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg.ne'
                  have hp2 : p * p ∣ d * y.2 :=
                    mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left d y.2))
                      (hpd.trans (Nat.gcd_dvd_right d y.2))
                  simp [moebius_eq_zero_of_not_squarefree (fun hsq => hp.not_isUnit (hsq p hp2))]
              rw [hmu1, hmu2]
              by_cases h1 : d.Coprime y.1 <;> by_cases h2 : d.Coprime y.2
              · simp only [if_pos h1, if_pos h2]
                calc
                  (μ d : ℝ) * (α (d * y.1) * (μ y.1 : ℝ) * (β (d * y.2) * (μ y.2 : ℝ)))
                      = (μ d : ℝ) * ((μ d : ℝ) * (μ d : ℝ)) *
                          (α (d * y.1) * (μ y.1 : ℝ) * (β (d * y.2) * (μ y.2 : ℝ))) := by
                        rw [hmud2]; ring
                  _ = _ := by ring
              · simp [h2]
              · simp [h1]
              · simp [h1]
          · simp [moebius_eq_zero_of_not_squarefree hsqd]

/-- Full Möbius-inversion factorization theorem for `EbadiDiv.FullWellFactorable`:
preserves exact pointwise identity for ALL `n : ℕ` (including non-squarefree `n`),
with verified support bounds `Q1/d`, `Q2/d`, cutoff `d ≤ min Q1 Q2`, and `OneBounded` factors. -/
theorem wellFactorable_mul_moebius {Q : ℝ} {f : ArithmeticFunction ℝ}
    (hf : EbadiDiv.FullWellFactorable Q f) :
    ∀ Q1 Q2 : ℝ, 1 ≤ Q1 → 1 ≤ Q2 → Q1 * Q2 = Q →
      ∃ α β : ArithmeticFunction ℝ,
        Scheme9.Supported Q1 α ∧ Scheme9.Supported Q2 β ∧
        Scheme9.OneBounded α ∧ Scheme9.OneBounded β ∧ f = α * β ∧
        (∀ d : ℕ, 1 ≤ d →
          Scheme9.Supported (Q1 / (d : ℝ)) (mulMoebius (shiftCoprime d α)) ∧
          Scheme9.Supported (Q2 / (d : ℝ)) (mulMoebius (shiftCoprime d β)) ∧
          Scheme9.OneBounded (mulMoebius (shiftCoprime d α)) ∧
          Scheme9.OneBounded (mulMoebius (shiftCoprime d β))) ∧
        (∀ n : ℕ, mulMoebius f n =
          ∑ d ∈ n.divisors with d ^ 2 ∣ n ∧ Nat.cast (R := ℝ) d ≤ min Q1 Q2,
            (μ d : ℝ) *
              ((mulMoebius (shiftCoprime d α) * mulMoebius (shiftCoprime d β)) (n / d ^ 2))) := by
  intro Q1 Q2 hQ1 hQ2 heq
  obtain ⟨α, β, hαs, hβs, hαb, hβb, rfl⟩ := hf Q1 Q2 hQ1 hQ2 heq
  refine ⟨α, β, hαs, hβs, hαb, hβb, rfl, ?_, ?_⟩
  · intro d hd
    exact ⟨supported_shiftCoprime_mulMoebius hd hαs,
           supported_shiftCoprime_mulMoebius hd hβs,
           oneBounded_shiftCoprime_mulMoebius hαb,
           oneBounded_shiftCoprime_mulMoebius hβb⟩
  · intro n
    change ((α * β) n) * (μ n : ℝ) = _
    rw [mul_moebius_eq_sum_d α β n]
    have hsub : (n.divisors.filter fun d : ℕ => d ^ 2 ∣ n ∧ Nat.cast (R := ℝ) d ≤ min Q1 Q2) ⊆
        n.divisors.filter (fun d : ℕ => d ^ 2 ∣ n) := by
      intro d hd; exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
    symm
    apply sum_subset hsub
    intro d hd hnd
    have hgt : min Q1 Q2 < (d : ℝ) := lt_of_not_ge (fun hle =>
      hnd (mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2, hle⟩))
    have hdp : 1 ≤ d := Nat.pos_of_ne_zero (by
      intro hz; subst hz
      have hmin : 0 ≤ min Q1 Q2 := le_min (by linarith) (by linarith)
      have h0 : (0 : ℝ) ≤ min Q1 Q2 := hmin
      have hgt0 : min Q1 Q2 < 0 := by simpa using hgt
      linarith)
    apply mul_eq_zero_of_right
    rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero; intro y hy
    have hne0 : n / d ^ 2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hy).2
    have hprod : y.1 * y.2 = n / d ^ 2 := (Nat.mem_divisorsAntidiagonal.mp hy).1
    have h1ge : (1 : ℝ) ≤ (y.1 : ℝ) := by
      exact_mod_cast Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero (hprod.symm ▸ hne0))
    have h2ge : (1 : ℝ) ≤ (y.2 : ℝ) := by
      exact_mod_cast Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero (hprod.symm ▸ hne0))
    rcases min_lt_iff.mp hgt with hgt1 | hgt2
    · have hzero : mulMoebius (shiftCoprime d α) y.1 = 0 := by
        by_contra hne
        have hle := supported_shiftCoprime_mulMoebius hdp hαs y.1 hne
        have : Q1 / (d : ℝ) < 1 := (div_lt_one (by exact_mod_cast hdp)).mpr hgt1
        linarith
      simp [hzero]
    · have hzero : mulMoebius (shiftCoprime d β) y.2 = 0 := by
        by_contra hne
        have hle := supported_shiftCoprime_mulMoebius hdp hβs y.2 hne
        have : Q2 / (d : ℝ) < 1 := (div_lt_one (by exact_mod_cast hdp)).mpr hgt2
        linarith
      simp [hzero]

/-- Exact divisor slice identity for `e ∣ D` when `e` and `D'` are squarefree and coprime. -/
def sliceFactor (e1 e2 : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun r => if e2.Coprime r then f (e1 * r) else 0, by simp⟩

/-- Exact divisor slice identity for `e ∣ D` when `e` and `D'` are squarefree and coprime. -/
theorem e_div_wf_split {e D' : ℕ} {α β : ArithmeticFunction ℝ}
    (he : Squarefree e) (hco : e.Coprime D') (hD' : Squarefree D') :
    (α * β) (e * D') =
      ∑ e1 ∈ e.divisors,
        (sliceFactor e1 (e / e1) α * sliceFactor (e / e1) e1 β) D' := by
  have he0 : e ≠ 0 := he.ne_zero
  have hD'0 : D' ≠ 0 := hD'.ne_zero
  have hprod0 : e * D' ≠ 0 := mul_ne_zero he0 hD'0
  rw [ArithmeticFunction.mul_apply]
  have hfib : (∑ x ∈ (e * D').divisorsAntidiagonal, α x.1 * β x.2) =
      ∑ e1 ∈ e.divisors,
        ∑ x ∈ (e * D').divisorsAntidiagonal.filter (fun x => x.1.gcd e = e1),
          α x.1 * β x.2 := by
    symm
    apply sum_fiberwise_of_maps_to
    intro x _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x.1 e, he0⟩
  rw [hfib]
  apply sum_congr rfl; intro e1 he1
  have he1d : e1 ∣ e := (Nat.mem_divisors.mp he1).1
  set e2 := e / e1
  have he12 : e1 * e2 = e := Nat.mul_div_cancel' he1d
  have hco_e : e1.Coprime e2 := Nat.coprime_of_squarefree_mul (he12.symm ▸ he)
  have he1p : 0 < e1 := Nat.pos_of_dvd_of_pos he1d (Nat.pos_of_ne_zero he0)
  have he2p : 0 < e2 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd he1d) (Nat.pos_of_ne_zero he0)
  rw [ArithmeticFunction.mul_apply]
  have hkeep : (∑ y ∈ D'.divisorsAntidiagonal,
        (if e2.Coprime y.1 then α (e1 * y.1) else 0) *
        (if e1.Coprime y.2 then β (e2 * y.2) else 0)) =
      ∑ y ∈ D'.divisorsAntidiagonal, α (e1 * y.1) * β (e2 * y.2) := by
    apply sum_congr rfl; intro y hy
    have hmul : y.1 * y.2 = D' := (Nat.mem_divisorsAntidiagonal.mp hy).1
    have hc1 : e2.Coprime y.1 :=
      (hco.coprime_dvd_left (Nat.div_dvd_of_dvd he1d)).coprime_dvd_right ⟨y.2, hmul.symm⟩
    have hc2 : e1.Coprime y.2 :=
      (hco.coprime_dvd_left he1d).coprime_dvd_right ⟨y.1, by rw [mul_comm, hmul]⟩
    rw [if_pos hc1, if_pos hc2]
  change _ = ∑ y ∈ D'.divisorsAntidiagonal,
      (if e2.Coprime y.1 then α (e1 * y.1) else 0) * (if e1.Coprime y.2 then β (e2 * y.2) else 0)
  rw [hkeep]
  refine (sum_bij (fun y _ => (e1 * y.1, e2 * y.2)) ?_ ?_ ?_ ?_).symm
  · intro y hy
    have hym : y.1 * y.2 = D' := (Nat.mem_divisorsAntidiagonal.mp hy).1
    have hpr : (e1 * y.1) * (e2 * y.2) = e * D' := by
      calc
        (e1 * y.1) * (e2 * y.2) = (e1 * e2) * (y.1 * y.2) := by ring
        _ = e * D' := by rw [he12, hym]
    have hgcd : (e1 * y.1).gcd e = e1 := by
      apply Nat.dvd_antisymm
      · have hd1 : (e1 * y.1).gcd e ∣ e1 * e2 := he12 ▸ Nat.gcd_dvd_right _ _
        have hc_y : ((e1 * y.1).gcd e).Coprime y.1 → (e1 * y.1).gcd e ∣ e1 := fun hcy =>
          hcy.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
        have hce2 : e2.Coprime y.1 :=
          (hco.coprime_dvd_left (Nat.div_dvd_of_dvd he1d)).coprime_dvd_right ⟨y.2, hym.symm⟩
        have hsq_p : (e1 * y.1).gcd e ∣ e1 * y.1 := Nat.gcd_dvd_left _ _
        have hco_g : ((e1 * y.1).gcd e).Coprime e2 := by
          apply Nat.coprime_of_dvd
          intro p hp hpg hpe2
          have hpd : p ∣ e1 * y.1 := hpg.trans hsq_p
          rcases hp.dvd_mul.mp hpd with hp1 | hpy1
          · exact hp.not_isUnit (hco_e.gcd_eq_one ▸ Nat.dvd_gcd hp1 hpe2 |> fun h =>
              by exact (Nat.dvd_one.mp h ▸ isUnit_one))
          · exact hp.not_isUnit (hce2.gcd_eq_one ▸ Nat.dvd_gcd hpe2 hpy1 |> fun h =>
              by exact (Nat.dvd_one.mp h ▸ isUnit_one))
        exact hco_g.dvd_of_dvd_mul_right hd1
      · exact Nat.dvd_gcd (dvd_mul_right e1 y.1) he1d
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hpr, hprod0⟩, hgcd⟩
  · intro y1 _ y2 _ heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left he1p (congrArg Prod.fst heq))
      (Nat.eq_of_mul_eq_mul_left he2p (congrArg Prod.snd heq))
  · intro x hx
    have hxm := mem_filter.mp hx
    have hpr : x.1 * x.2 = e * D' := (Nat.mem_divisorsAntidiagonal.mp hxm.1).1
    have hgcd : x.1.gcd e = e1 := hxm.2
    have h1d : e1 ∣ x.1 := hgcd ▸ Nat.gcd_dvd_left x.1 e
    have h2d : e2 ∣ x.2 := by
      have hce : e2.Coprime x.1 := by
        apply Nat.coprime_of_dvd
        intro p hp hpe2 hpx1
        have hp_g : p ∣ e1 := hgcd ▸ Nat.dvd_gcd hpx1 (hpe2.trans (Nat.div_dvd_of_dvd he1d))
        exact hp.not_dvd_one (hco_e.gcd_eq_one ▸ Nat.dvd_gcd hp_g hpe2)
      exact hce.dvd_of_dvd_mul_left (show e2 ∣ x.1 * x.2 by rw [hpr]; exact (Nat.div_dvd_of_dvd he1d).trans (dvd_mul_right e D'))
    obtain ⟨y1, hy1⟩ := h1d
    obtain ⟨y2, hy2⟩ := h2d
    have hmul_y : y1 * y2 = D' := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he0)
      calc
        e * (y1 * y2) = (e1 * y1) * (e2 * y2) := by rw [← he12]; ring
        _ = x.1 * x.2 := by rw [← hy1, ← hy2]
        _ = e * D' := hpr
    exact ⟨(y1, y2), Nat.mem_divisorsAntidiagonal.mpr ⟨hmul_y, hD'0⟩,
      Prod.ext hy1.symm hy2.symm⟩
  · intro _ _; rfl

/-- Shifted-prime well-factorable discrepancy for modulus `D * e * a * b` with `e ∣ D`. -/
def shiftedWFErrorTerm (N e a b : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ D ∈ Icc 1 (2 * N),
    if e ∣ D ∧ D.Coprime (a * b) then
      lam D * (μ D : ℝ) *
        (((hits N (D * e * (a * b))).card : ℝ) - primeMass N / ((D * e * (a * b)).totient : ℝ))
    else 0

/-- Explicit unproved analytic number theory predicate (NOT a postulate):
well-factorable shifted-prime distribution at level `θ` (e.g. Maynard / BFI `θ = 4/7`)
for `2q - 1 ≡ 0 (mod D * e * a * b)` with `e ≤ (log N)^{B'}`, `a, b ≤ U = X^η`,
and `λ` well-factorable at level `X^{θ - δ}`. -/
def ShiftedPrimeWFLevel (θ : ℝ) : Prop :=
  ∀ (B : ℕ) (δ : ℝ), 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (lam : ℕ → ℝ) (e a b : ℕ),
        1 ≤ e → 1 ≤ a → 1 ≤ b →
        (a * b).Coprime (2 * e) →
        (e : ℝ) * ((a * b : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) →
        Scheme9.WellFactorable ((2 * (N : ℝ)) ^ (θ - δ)) (toArith lam) →
        |shiftedWFErrorTerm N e a b lam| ≤
          C * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ B)

/-- Explicit predicate stating that the exact main term of `convMainE`
(matching R5-C's `E_main(N, U)`) is negligible. -/
def HighMainTermNegligible (s : Predicates) (w : ℕ → ℕ → ℝ) (E0 : ℕ → ℕ) : Prop :=
  negligible (fun N =>
    - ∑ D ∈ Icc 1 (2 * N), high w N D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0 N, (μ e : ℝ) *
          ∑ a ∈ cols (actualCut s N).U D, (μ a : ℝ) *
            ∑ b ∈ cols (actualCut s N).U D, (μ b : ℝ) *
              (primeMass N / ((D * e * (a * b)).totient : ℝ)))

/-- Exact decomposition of `convMainE` into its Euler main term and its `shiftedWFErrorTerm` sum. -/
theorem convMainE_eq_main_add_err (U E0 N : ℕ) (u : ℕ → ℝ) :
    convMainE U E0 N u =
      (- ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ))) +
      (- ∑ e ∈ Icc 1 E0, (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b u else 0) := by
  have h1 : convMainE U E0 N u =
      (- ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ))) +
      (- ∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (((hits N (D * e * (a * b))).card : ℝ) -
                  primeMass N / ((D * e * (a * b)).totient : ℝ))) := by
    unfold convMainE
    rw [← neg_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro D _
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro e _
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro a _
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro b _; ring
  rw [h1]
  congr 2
  -- Reorder the finite sums `(D, e, a, b) ↦ (e, a, b, D)`
  have hre : (∑ D ∈ Icc 1 (2 * N), u D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (((hits N (D * e * (a * b))).card : ℝ) -
                primeMass N / ((D * e * (a * b)).totient : ℝ))) =
      ∑ D ∈ Icc 1 (2 * N), ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
        if e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D) then
          (μ e : ℝ) * (μ a : ℝ) * (μ b : ℝ) * (u D * (μ D : ℝ) *
            (((hits N (D * e * (a * b))).card : ℝ) -
              primeMass N / ((D * e * (a * b)).totient : ℝ)))
        else 0 := by
    apply sum_congr rfl; intro D hD
    have dp : 0 < D := (mem_Icc.mp hD).1
    rw [mul_sum]
    have hD_e : (D.divisors.filter (· ≤ E0)) = (Icc 1 E0).filter (· ∣ D) := by
      ext e; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hdv, _⟩, hle⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdv dp, hle⟩, hdv⟩
      · rintro ⟨⟨_, hle⟩, hdv⟩; exact ⟨⟨hdv, dp.ne'⟩, hle⟩
    rw [hD_e, sum_filter]
    apply sum_congr rfl; intro e _
    by_cases hed : e ∣ D
    · rw [if_pos hed, cols, mul_sum, mul_sum]
      rw [sum_filter]
      apply sum_congr rfl; intro a _
      by_cases ha : a.Coprime (2 * D)
      · rw [if_pos ha, mul_sum, mul_sum, mul_sum]
        rw [sum_filter]
        apply sum_congr rfl; intro b _
        by_cases hb : b.Coprime (2 * D)
        · rw [if_pos hb, if_pos ⟨hed, ha, hb⟩]; ring
        · rw [if_neg hb, if_neg (fun h => hb h.2.2)]
      · rw [if_neg ha]
        symm; exact sum_eq_zero fun b _ => if_neg fun h => ha h.2.1
    · rw [if_neg hed]
      symm; exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => if_neg fun h => hed h.1
  rw [hre, sum_comm]
  apply sum_congr rfl; intro e _
  rw [mul_sum]
  calc
    ∑ D ∈ Icc 1 (2 * N), ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
        (if e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D) then
          (μ e : ℝ) * (μ a : ℝ) * (μ b : ℝ) * (u D * (μ D : ℝ) *
            (((hits N (D * e * (a * b))).card : ℝ) -
              primeMass N / ((D * e * (a * b)).totient : ℝ))) else 0)
        = ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, ∑ D ∈ Icc 1 (2 * N),
            if e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D) then
              (μ e : ℝ) * (μ a : ℝ) * (μ b : ℝ) * (u D * (μ D : ℝ) *
                (((hits N (D * e * (a * b))).card : ℝ) -
                  primeMass N / ((D * e * (a * b)).totient : ℝ))) else 0 := by
          rw [sum_comm]; apply sum_congr rfl; intro a _; exact sum_comm
    _ = ∑ a ∈ Icc 1 U, (μ e : ℝ) * ((μ a : ℝ) * ∑ b ∈ Icc 1 U, (μ b : ℝ) *
          if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b u else 0) := by
          apply sum_congr rfl; intro a _
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro b _
          by_cases hco : (a * b).Coprime (2 * e)
          · rw [if_pos hco, shiftedWFErrorTerm, mul_sum, mul_sum, mul_sum]
            apply sum_congr rfl; intro D _
            by_cases hed : e ∣ D
            · have hiff : (a.Coprime (2 * D) ∧ b.Coprime (2 * D)) ↔ D.Coprime (a * b) := by
                have h2a : a.Coprime 2 := (Nat.coprime_mul_iff_left.mp hco).1 |>
                  (fun h => (Nat.coprime_mul_iff_right.mp h).1)
                have h2b : b.Coprime 2 := (Nat.coprime_mul_iff_left.mp hco).2 |>
                  (fun h => (Nat.coprime_mul_iff_right.mp h).1)
                constructor
                · rintro ⟨haD, hbD⟩
                  exact ((Nat.coprime_mul_iff_right.mp haD).2.mul_left
                    (Nat.coprime_mul_iff_right.mp hbD).2).symm
                · intro hDab
                  exact ⟨Nat.coprime_mul_iff_right.mpr ⟨h2a, (Nat.coprime_mul_iff_right.mp hDab).1.symm⟩,
                         Nat.coprime_mul_iff_right.mpr ⟨h2b, (Nat.coprime_mul_iff_right.mp hDab).2.symm⟩⟩
              simp only [hed, true_and, hiff]
              by_cases hDab : D.Coprime (a * b)
              · rw [if_pos hDab, if_pos hDab]; ring
              · rw [if_neg hDab, if_neg hDab]; ring
            · simp [hed]
          · rw [if_neg hco, mul_zero, mul_zero, mul_zero]
            apply sum_eq_zero; intro D _
            by_cases hcond : e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D)
            · exfalso; apply hco
              have h2e : (2 * e) ∣ (2 * D) := Nat.mul_dvd_mul_left 2 hcond.1
              exact (hcond.2.1.coprime_dvd_right h2e).mul_left (hcond.2.2.coprime_dvd_right h2e)
            · simp [hcond]

/-- Conditional `TypeI_high` negligibility from `ShiftedPrimeWFLevel (4/7)`,
combining `convTypeI_eq_mainE_add_tailE`, `convTailE_bound_log_cut`, and
`convMainE_eq_main_add_err`. -/
theorem typeI_high_negligible_of_wf_4_7 {s : Predicates} {K : ℕ} {w : ℕ → ℕ → ℝ} {δ : ℝ}
    (hδ : 1 / 2500 < δ)
    (hsup : shortSupport w)
    (hctrl : controlled w K)
    (hwf_high : ∀ᶠ N : ℕ in atTop,
      Scheme9.WellFactorable ((2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ)) (toArith (high w N)))
    (hwf_level : ShiftedPrimeWFLevel (4 / 7))
    (hmain : ∀ B' : ℕ, HighMainTermNegligible s w (fun N => ⌊log N ^ B'⌋₊)) :
    negligible (term (actualCut s) (high w) typeI) := by
  intro B c hc
  let B' : ℕ := 2 * (B + 2 ^ (K + 1) + 4)
  have hB'_ge : 2 * (B + 2 ^ (K + 1) + 4) ≤ B' := le_rfl
  obtain ⟨C, hC, hwf_bd⟩ := hwf_level (B + 3) δ (by linarith)
  have hlog_top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc3 : 0 < c / 3 := by positivity
  -- Show `(log N)^{B'} * (2N)^{2/10000} ≤ (2N)^{δ/2}` eventually since `δ/2 > 1/5000 = 2/10000`
  have hsmall_eab : ∀ᶠ N : ℕ in atTop,
      (⌊log N ^ B'⌋₊ : ℝ) * (((cutU N * cutU N : ℕ) : ℝ)) ≤ (2 * (N : ℝ)) ^ (δ / 2) := by
    have hgap : (0 : ℝ) < δ / 2 - 2 / 10000 := by linarith
    have hlog_pow := (isLittleO_log_rpow_rpow_atTop (B' : ℝ) hgap).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog_pow] with N hN hlp
    change ‖log N ^ (B' : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (δ / 2 - 2 / 10000)‖ at hlp
    have hln : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlp' : log N ^ B' ≤ (N : ℝ) ^ (δ / 2 - 2 / 10000) := by
      simpa only [Real.norm_eq_abs, one_mul, rpow_natCast,
        abs_of_nonneg (pow_nonneg hln B'),
        abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) _)] using hlp
    have hN2 : (N : ℝ) ^ (δ / 2 - 2 / 10000) ≤ (2 * (N : ℝ)) ^ (δ / 2 - 2 / 10000) :=
      rpow_le_rpow (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) N]) hgap.le
    have hE0 : (⌊log N ^ B'⌋₊ : ℝ) ≤ log N ^ B' := Nat.floor_le (pow_nonneg hln B')
    have hU : (cutU N : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) :=
      Nat.floor_le (by positivity)
    calc
      (⌊log N ^ B'⌋₊ : ℝ) * (((cutU N * cutU N : ℕ) : ℝ))
          ≤ (2 * (N : ℝ)) ^ (δ / 2 - 2 / 10000) *
              ((2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000)) := by
            rw [Nat.cast_mul]
            exact mul_le_mul (hE0.trans (hlp'.trans hN2))
              (mul_le_mul hU hU (Nat.cast_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ (δ / 2) := by
            rw [← rpow_add (by positivity), ← rpow_add (by positivity)]
            congr 1; ring
  filter_upwards [typeI_high_eq_convPart_eventually s hsup,
    convTailE_bound_log_cut s hctrl hB'_ge hc3,
    hmain B' B (c / 3) hc3,
    hwf_high, hwf_bd, hsmall_eab,
    eventually_ge_atTop 2,
    hlog_top.eventually_ge_atTop (max 2 (24 * C / c))]
    with N heq htail_bd hmain_bd hwfN hbdN heab hN hlog_ge
  change max 2 (24 * C / c) ≤ log N at hlog_ge
  have hl2 : 2 ≤ log N := le_trans (le_max_left _ _) hlog_ge
  have hlc : 24 * C / c ≤ log N := le_trans (le_max_right _ _) hlog_ge
  have hlp : 0 < log N := by linarith
  set E0 := ⌊log N ^ B'⌋₊
  set U := (actualCut s N).U
  have herr_bd : |(- ∑ e ∈ Icc 1 E0, (μ e : ℝ) *
      ∑ a ∈ Icc 1 U, (μ a : ℝ) *
        ∑ b ∈ Icc 1 U, (μ b : ℝ) *
          if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b (high w N) else 0)| ≤
      8 * C * (N : ℝ) / log N ^ (B + 1) := by
    rw [abs_neg]
    calc
      |∑ e ∈ Icc 1 E0, (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b (high w N) else 0|
          ≤ ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
              C * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ (B + 3)) := by
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro e he
            rw [abs_mul]
            apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound e)).trans
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro a ha
            rw [abs_mul]
            apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound a)).trans
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro b hb
            rw [abs_mul]
            apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound b)).trans
            by_cases hco : (a * b).Coprime (2 * e)
            · rw [if_pos hco]
              have hle_eab : (e : ℝ) * ((a * b : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) := by
                apply le_trans _ heab
                apply mul_le_mul (by exact_mod_cast (mem_Icc.mp he).2)
                  (by exact_mod_cast Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2)
                  (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              exact hbdN (high w N) e a b (mem_Icc.mp he).1 (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
                hco hle_eab hwfN
            · rw [if_neg hco, abs_zero]; positivity
      _ = (C * (N : ℝ) / log N ^ (B + 3)) *
            (∑ e ∈ Icc 1 E0, (1 : ℝ) / (e : ℝ) ^ 2) *
            (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 := by
            rw [pow_two, sum_mul_sum]
            calc
              ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
                  C * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ (B + 3))
                  = ∑ e ∈ Icc 1 E0, (C * (N : ℝ) / log N ^ (B + 3)) * ((1 : ℝ) / (e : ℝ) ^ 2) *
                      (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, (1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (b : ℝ))) := by
                    apply sum_congr rfl; intro e _
                    rw [mul_sum]; apply sum_congr rfl; intro a _
                    rw [mul_sum]; apply sum_congr rfl; intro b _
                    ring
              _ = (C * (N : ℝ) / log N ^ (B + 3)) *
                    (∑ e ∈ Icc 1 E0, (1 : ℝ) / (e : ℝ) ^ 2) *
                    (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, (1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (b : ℝ))) := by
                    rw [← sum_mul, ← mul_sum]
      _ ≤ (C * (N : ℝ) / log N ^ (B + 3)) * 2 * (4 * log N ^ 2) := by
            have he_sum : (∑ e ∈ Icc 1 E0, (1 : ℝ) / (e : ℝ) ^ 2) ≤ 2 := by
              by_cases hE0 : E0 = 0
              · simp [hE0]
              have hset : Icc 1 E0 = insert 1 (Icc 2 E0) := by
                ext e; simp only [mem_Icc, mem_insert]; omega
              rw [hset, sum_insert (by simp)]
              have ht := inv_sq_tail_le (E0 := 1) (M := E0) le_rfl
              norm_num at ht ⊢; linarith
            have ha_sum : (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 ≤ 4 * log N ^ 2 := by
              by_cases hU0 : U = 0
              · simp [hU0]; positivity
              have hU1 : 1 ≤ U := Nat.pos_of_ne_zero hU0
              have h1 := harmonic_sum_le_one_add_log hU1
              have hU_le : U ≤ 2 * N := by
                change cutU N ≤ 2 * N
                unfold cutU
                apply Nat.floor_le_of_le
                exact (rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast (show 1 ≤ 2 * N by omega))
                  (by norm_num : (1 : ℝ) / 10000 ≤ 1)).trans_eq
                  (by rw [rpow_one]; push_cast; rfl)
              have hlogU : log (U : ℝ) ≤ log N + 1 := by
                have := log_le_log (show (0 : ℝ) < (U : ℝ) by exact_mod_cast hU1) (show (U : ℝ) ≤ ((2 * N : ℕ) : ℝ) by exact_mod_cast hU_le)
                rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at this
                linarith [Real.log_two_lt_d9]
              have hnn : 0 ≤ ∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ) :=
                sum_nonneg fun _ _ => by positivity
              calc
                (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2
                    ≤ (2 * log N) ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
                _ = 4 * log N ^ 2 := by ring
            apply mul_le_mul _ ha_sum (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left he_sum (by positivity)
      _ = 8 * C * (N : ℝ) / log N ^ (B + 1) := by
            rw [show B + 3 = (B + 1) + 2 by omega, pow_add]
            field_simp; ring
  have herr_mul : |(- ∑ e ∈ Icc 1 E0, (μ e : ℝ) *
      ∑ a ∈ Icc 1 U, (μ a : ℝ) *
        ∑ b ∈ Icc 1 U, (μ b : ℝ) *
          if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b (high w N) else 0)| *
      log N ^ B ≤ c / 3 * (N : ℝ) := by
    apply (mul_le_mul_of_nonneg_right herr_bd (pow_nonneg hlp.le B)).trans
    rw [pow_succ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hk := (div_le_iff₀ hc).mp hlc
    have hk2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ (N : ℝ) * log N ^ B by positivity)
    nlinarith
  have hterm_eq : term (actualCut s) (high w) convTypeI N =
      term (actualCut s) (fun _ => high w N) convTypeI N := rfl
  rw [heq, hterm_eq, convTypeI_eq_mainE_add_tailE s (high w N) N E0,
      convMainE_eq_main_add_err U E0 N (high w N)]
  have htri : |((- ∑ D ∈ Icc 1 (2 * N), high w N D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (primeMass N / ((D * e * (a * b)).totient : ℝ))) +
      (- ∑ e ∈ Icc 1 E0, (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b (high w N) else 0)) +
      convTailE U E0 N (high w N)| ≤
      |(- ∑ D ∈ Icc 1 (2 * N), high w N D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (primeMass N / ((D * e * (a * b)).totient : ℝ)))| +
      |(- ∑ e ∈ Icc 1 E0, (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTerm N e a b (high w N) else 0)| +
      |convTailE U E0 N (high w N)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hlp.le B)
  linarith

/-- End-to-end conditional bridge: `ShiftedPrimeWFLevel (4/7)` + `HighMainTermNegligible`
+ `WellFactorable` at level `X^{4/7 - δ}` → `excision_from_high` → `smoothed_suboctave_finiteness`. -/
theorem wf_bridge_prime_finiteness {s : Predicates} {K : ℕ} {w : ℕ → ℕ → ℝ} {δ : ℝ}
    (hδ : 1 / 2500 < δ)
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (hctrl : controlled w K)
    (hwf_high : ∀ᶠ N : ℕ in atTop,
      Scheme9.WellFactorable ((2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ)) (toArith (high w N)))
    (hwf_level : ShiftedPrimeWFLevel (4 / 7))
    (hmain : ∀ B' : ℕ, HighMainTermNegligible s w (fun N => ⌊log N ^ B'⌋₊))
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  smoothed_suboctave_finiteness
    (excision_from_high b ma
      (typeI_high_negligible_of_wf_4_7 hδ sup hctrl hwf_high hwf_level hmain) sh) g

end
end Erdos287PrimeTheory.Scheme23WellFactorable
