import Erdos287PrimeTheory.Scheme23WellFactorable

/-!
# Round 7 Path B: Unconditional Main Term, Bilinear Bridge, and `η`-Parameterized Low Type I

This module extends `Erdos287PrimeTheory.Scheme23WellFactorable` with:
1. An unconditional proof of `HighMainTermNegligible` from `shortSupport w` and
   `controlled w K` (using `Scheme19Actual.uniform_mixed_main`), eliminating one
   of the two unproved hypotheses from `wf_bridge_prime_finiteness`.
2. Closure of R6-B's structural obstruction B10 via `BilinearShiftedPrimeLevel θ`
   (aligned directly with Maynard / BFI bilinear `(Q1, Q2)` slices, with exact
   odd-modulus parity and zero `Squarefree D'` restriction on the bilinear input).
   Using `e_div_wf_split`, `mul_moebius_eq_sum_d`, and unconditional `1 / d^2`
   truncation, we prove `typeI_high_negligible_of_bilinear_4_7` and
   `wf_bridge_prime_finiteness_bilinear` directly from
   `BilinearShiftedPrimeLevel (4 / 7)`.
3. Full `η`-parameterization of `uniform_mixed_main_eta`, `LimitsEta`,
   `comparison_cost_eta`, `actual_rows_negligible_eta`, and
   `actual_low_typeI_eta` for arbitrary `η ∈ (0, 1 / 10)`.
-/

namespace Erdos287PrimeTheory.Scheme24UnconditionalMain
open Finset Filter Real
open Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open Erdos287PrimeTheory.Scheme19Actual Erdos287PrimeTheory.Scheme22HighTypeI
open Erdos287PrimeTheory.Scheme23WellFactorable
open Erdos287PrimeTheory.Chen
open Erdos287
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1700000

/-! ## Section 1: Unconditional proof of `HighMainTermNegligible` -/

/-- Exact multiplicative bound on `tau` (reusing `Scheme16Div.card_mul_real`). -/
theorem tau_mul_le (m n : ℕ) : tau (m * n) ≤ tau m * tau n := by
  unfold tau
  exact Erdos287.Scheme16Div.card_mul_real m n

/-- Helper: `log (↑(2 * N)) ≤ 2 * log N` for `log N ≥ 1`. -/
theorem log_two_mul_le {N : ℕ} (hN : 1 ≤ N) (hlg : 1 ≤ log N) :
    log (↑(2 * N : ℕ) : ℝ) ≤ 2 * log N := by
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
  linarith [Real.log_two_lt_d9]

/-- Helper: `∑_{a ∈ Icc 1 M} wt a ≤ (4 * log N)^2` for `M ≤ 2 * N` and `log N ≥ 1`. -/
theorem sum_wt_le_four_log_sq {M N : ℕ} (hN : 1 ≤ N) (hlg : 1 ≤ log N) (hM : M ≤ 2 * N) :
    (∑ a ∈ Icc 1 M, wt a) ≤ (4 * log N) ^ 2 := by
  have hlog2N_1 : 1 ≤ log (↑(2 * N : ℕ) : ℝ) :=
    hlg.trans (log_le_log (by positivity) (by exact_mod_cast (show N ≤ 2 * N by omega)))
  have hlog2N := log_two_mul_le hN hlg
  calc
    ∑ a ∈ Icc 1 M, wt a
        ≤ ∑ a ∈ Icc 1 (2 * N), wt a :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hM) (fun i _ _ => wt_nonneg i)
    _ ≤ (2 * log (↑(2 * N : ℕ) : ℝ)) ^ 2 := by
          simpa [wt] using harmonic_bound 1 (show 0 < 2 * N by omega) hlog2N_1
    _ ≤ (4 * log N) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Helper: `∑_{D ∈ Icc 1 (2 * N)} tau D ^ K * wt D ≤ (4 * log N) ^ (2 ^ (K + 1))`. -/
theorem sum_tau_pow_wt_le (K : ℕ) {N : ℕ} (hN : 1 ≤ N) (hlg : 1 ≤ log N) :
    (∑ D ∈ Icc 1 (2 * N), tau D ^ K * wt D) ≤ (4 * log N) ^ (2 ^ (K + 1)) := by
  have hlog2N_1 : 1 ≤ log (↑(2 * N : ℕ) : ℝ) :=
    hlg.trans (log_le_log (by positivity) (by exact_mod_cast (show N ≤ 2 * N by omega)))
  have hlog2N := log_two_mul_le hN hlg
  have hrew : (∑ D ∈ Icc 1 (2 * N), tau D ^ K * wt D) =
      ∑ D ∈ Icc 1 (2 * N), (D.divisors.card : ℝ) ^ (K + 1) / (D : ℝ) := by
    apply sum_congr rfl; intro D _
    unfold tau wt; rw [pow_succ]; ring
  rw [hrew]
  exact (harmonic_bound (K + 1) (show 0 < 2 * N by omega) hlog2N_1).trans
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

/-- Helper: `cutU N ≤ 2 * N` for `1 ≤ N`. -/
theorem cutU_le_two_mul {N : ℕ} (hN : 1 ≤ N) : cutU N ≤ 2 * N := by
  unfold cutU
  apply Nat.floor_le_of_le
  exact (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ 2 * N by omega))
    (by norm_num : (1 : ℝ) / 10000 ≤ 1)).trans_eq
    (by rw [rpow_one]; push_cast; rfl)

/-- Helper: `(2 * N)^(4/7) ≤ N` eventually. -/
theorem high_D_le_N_eventually :
    ∀ᶠ N : ℕ in atTop, (2 * (N : ℝ)) ^ ((4 : ℝ) / 7) ≤ (N : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    eventual_power_compare (C := (2 : ℝ) ^ ((4 : ℝ) / 7))
      (show (4 : ℝ) / 7 < 1 by norm_num)] with N _ h
  rw [mul_rpow (by norm_num) (by positivity)]
  rwa [rpow_one] at h

/-- Helper: `D * e * a ≤ N` eventually whenever `D ≤ (2 * N)^(4/7)`, `e ≤ (log N)^B'`,
and `a ≤ cutU N`. -/
theorem high_Dea_le_N_eventually (B' : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (2 * (N : ℝ)) ^ ((4 : ℝ) / 7) * log N ^ B' * (cutU N : ℝ) ≤ (N : ℝ) := by
  have hlog_pow := (isLittleO_log_rpow_rpow_atTop (B' : ℝ)
    (show (0 : ℝ) < 1 / 10 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog_pow,
    eventual_power_compare (C := (2 : ℝ) ^ ((4 : ℝ) / 7 + 1 / 10000))
      (show (4 : ℝ) / 7 + 1 / 10 + 1 / 10000 < 1 by norm_num)] with N hN hlp hcmp
  change ‖log N ^ (B' : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ ((1 : ℝ) / 10)‖ at hlp
  have hln : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlp' : log N ^ B' ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
    simpa only [Real.norm_eq_abs, one_mul, rpow_natCast,
      abs_of_nonneg (pow_nonneg hln B'),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) _)] using hlp
  have hU : (cutU N : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) :=
    Nat.floor_le (by positivity)
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  calc
    (2 * (N : ℝ)) ^ ((4 : ℝ) / 7) * log N ^ B' * (cutU N : ℝ)
        ≤ (2 * (N : ℝ)) ^ ((4 : ℝ) / 7) * (N : ℝ) ^ ((1 : ℝ) / 10) *
            (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) := by
          apply mul_le_mul _ hU (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hlp' (by positivity)
    _ = (2 : ℝ) ^ ((4 : ℝ) / 7 + 1 / 10000) *
          (N : ℝ) ^ ((4 : ℝ) / 7 + 1 / 10 + 1 / 10000) := by
          rw [mul_rpow (by norm_num) hNp.le, mul_rpow (by norm_num) hNp.le]
          rw [rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [rpow_add hNp, rpow_add hNp]
          ring
    _ ≤ (N : ℝ) := by rwa [rpow_one] at hcmp

/-- Unconditional negligibility of the main term restricted by an arbitrary predicate
`P : ℕ → Prop` on `D`, for `E0 N = ⌊log N ^ B'⌋₊`. -/
theorem highMainTerm_pred_negligible_of_controlled (s : Predicates) {K : ℕ}
    {w : ℕ → ℕ → ℝ} (B' : ℕ) (P : ℕ → Prop)
    (hsup : shortSupport w) (hctrl : controlled w K) :
    negligible (fun N =>
      - ∑ D ∈ Icc 1 (2 * N), if P D then high w N D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ ⌊log N ^ B'⌋₊, (μ e : ℝ) *
            ∑ a ∈ cols (actualCut s N).U D, (μ a : ℝ) *
              ∑ b ∈ cols (actualCut s N).U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) := by
  intro B c hc
  let B_in : ℕ := B + 2 ^ (K + 1) + 5
  have hlog_top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let C_req : ℝ := max 1 (4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) / c)
  have hE0_le_N : ∀ᶠ N : ℕ in atTop, ⌊log N ^ B'⌋₊ ≤ 2 * N := by
    have hlp := (isLittleO_log_rpow_rpow_atTop (B' : ℝ)
      (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlp] with N hN h
    change ‖log N ^ (B' : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (1 : ℝ)‖ at h
    have hln : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have h' : log N ^ B' ≤ (N : ℝ) := by
      simpa only [Real.norm_eq_abs, one_mul, rpow_natCast, rpow_one,
        abs_of_nonneg (pow_nonneg hln B'),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
    exact Nat.floor_le_of_le (h'.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]))
  filter_upwards [hsup, hctrl, uniform_mixed_main B_in,
    high_D_le_N_eventually, high_Dea_le_N_eventually B', hE0_le_N,
    eventually_ge_atTop 2, hlog_top.eventually_ge_atTop C_req]
    with N hsupN hctrlN hunif hD_N hDea_N hE0_N hN hlg_ge
  change C_req ≤ log N at hlg_ge
  have hlg : 1 ≤ log N := le_trans (le_max_left _ _) hlg_ge
  have hlc : 4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) / c ≤ log N := le_trans (le_max_right _ _) hlg_ge
  have hlp : 0 < log N := by linarith
  have hN1 : 1 ≤ N := by omega
  set U := (actualCut s N).U
  set E0 := ⌊log N ^ B'⌋₊
  have hln : 0 ≤ log N := hlp.le
  have hinner (D : ℕ) (hD : D ∈ Icc 1 (2 * N)) (hnz : high w N D ≠ 0)
      (e : ℕ) (he : e ∈ D.divisors.filter (· ≤ E0))
      (a : ℕ) (ha : a ∈ cols U D) :
      |∑ b ∈ cols U D, (μ b : ℝ) * (primeMass N / ((D * e * (a * b)).totient : ℝ))| ≤
        4 * (N : ℝ) * wt D * wt e * wt a / log N ^ B_in := by
    have hDp : 0 < D := (mem_Icc.mp hD).1
    have hep : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp he).1).1 hDp
    have hap : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have haU : a ≤ U := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hDeap : 0 < D * e * a := Nat.mul_pos (Nat.mul_pos hDp hep) hap
    have hw_nz : w N D ≠ 0 := by
      intro hz; apply hnz; unfold high; simp [hz]
    have hD_bd : (D : ℝ) ≤ (2 * (N : ℝ)) ^ ((4 : ℝ) / 7) := hsupN D hD hw_nz
    have hD_le_N : D ≤ N := Nat.cast_le.mp (hD_bd.trans hD_N)
    have he_le : (e : ℝ) ≤ log N ^ B' :=
      (Nat.cast_le.mpr (mem_filter.mp he).2).trans (Nat.floor_le (pow_nonneg hln B'))
    have hDea_le_N : D * e * a ≤ N := by
      apply Nat.cast_le (α := ℝ).mp
      push_cast
      have h1 : (D : ℝ) * (e : ℝ) * (a : ℝ) ≤
          (2 * (N : ℝ)) ^ ((4 : ℝ) / 7) * log N ^ B' * (cutU N : ℝ) := by
        apply mul_le_mul _ (Nat.cast_le.mpr haU) (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul hD_bd he_le (Nat.cast_nonneg _) (by positivity)
      exact h1.trans hDea_N
    have heq : (∑ b ∈ cols U D, (μ b : ℝ) * (primeMass N / ((D * e * (a * b)).totient : ℝ))) =
        primeMass N * (1 / ((D * e * a).totient : ℝ)) * mixedMain U D (D * e * a) := by
      unfold mixedMain cols
      rw [mul_sum]
      apply sum_congr rfl; intro b _
      have hpos : (0 : ℝ) < ((D * e * a).totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hDeap)
      rw [show D * e * (a * b) = (D * e * a) * b by ring]
      field_simp
    have htot : (1 : ℝ) / ((D * e * a).totient : ℝ) ≤ wt D * wt e * wt a :=
      (totient_bound hDeap).trans
        ((wt_mul (D * e) a).trans (mul_le_mul_of_nonneg_right (wt_mul D e) (wt_nonneg a)))
    have hmix : |mixedMain U D (D * e * a)| ≤ 1 / log N ^ B_in :=
      hunif D (D * e * a) hDp hD_le_N hDeap hDea_le_N
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 : ℝ) / ((D * e * a).totient : ℝ) by positivity)]
    calc
      |primeMass N| * (1 / ((D * e * a).totient : ℝ)) * |mixedMain U D (D * e * a)|
          ≤ (4 * (N : ℝ) * (wt D * wt e * wt a)) * (1 / log N ^ B_in) :=
            mul_le_mul (mul_le_mul (primeMass_le hN1) htot (by positivity) (by positivity))
              hmix (abs_nonneg _) (by have := wt_nonneg D; have := wt_nonneg e; have := wt_nonneg a; positivity)
      _ = 4 * (N : ℝ) * wt D * wt e * wt a / log N ^ B_in := by ring
  have hsum_bd : |- ∑ D ∈ Icc 1 (2 * N), if P D then high w N D * (μ D : ℝ) *
      ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
        ∑ a ∈ cols U D, (μ a : ℝ) *
          ∑ b ∈ cols U D, (μ b : ℝ) *
            (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0| ≤
      4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) * (N : ℝ) / log N ^ (B + 1) := by
    rw [abs_neg]
    calc
      |∑ D ∈ Icc 1 (2 * N), if P D then high w N D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0|
          ≤ ∑ D ∈ Icc 1 (2 * N), (4 * (N : ℝ) / log N ^ B_in) * (tau D ^ K * wt D) *
              (∑ e ∈ Icc 1 (2 * N), wt e) * (∑ a ∈ Icc 1 U, wt a) := by
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro D hD
            by_cases hPD : P D
            · rw [if_pos hPD]
              by_cases hnz : high w N D = 0
              · rw [hnz, zero_mul, zero_mul, abs_zero]
                have h1 : 0 ≤ ∑ e ∈ Icc 1 (2 * N), wt e := sum_nonneg fun i _ => wt_nonneg i
                have h2 : 0 ≤ ∑ a ∈ Icc 1 U, wt a := sum_nonneg fun i _ => wt_nonneg i
                have h3 : 0 ≤ tau D ^ K * wt D := mul_nonneg (by unfold tau; positivity) (wt_nonneg D)
                positivity
              · have hD_cap : |high w N D| ≤ tau D ^ K := by
                  unfold high at hnz ⊢
                  split_ifs with hhi
                  · exact hctrlN D hD
                  · simp [hhi] at hnz
                rw [abs_mul, abs_mul]
                have hmuD : |high w N D| * |(μ D : ℝ)| ≤ tau D ^ K :=
                  (mul_le_of_le_one_right (abs_nonneg _) (mu_bound D)).trans hD_cap
                have hsub_e : D.divisors.filter (· ≤ E0) ⊆ Icc 1 (2 * N) := by
                  intro e he
                  have hDp : 0 < D := (mem_Icc.mp hD).1
                  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp he).1).1 hDp,
                    (mem_filter.mp he).2.trans hE0_N⟩
                have hsub_a : cols U D ⊆ Icc 1 U := filter_subset _ _
                have he_sum : |∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
                    ∑ a ∈ cols U D, (μ a : ℝ) *
                      ∑ b ∈ cols U D, (μ b : ℝ) *
                        (primeMass N / ((D * e * (a * b)).totient : ℝ))| ≤
                    (4 * (N : ℝ) / log N ^ B_in) * wt D *
                      (∑ e ∈ Icc 1 (2 * N), wt e) * (∑ a ∈ Icc 1 U, wt a) := by
                  calc
                    _ ≤ ∑ e ∈ D.divisors with e ≤ E0, ∑ a ∈ cols U D,
                          4 * (N : ℝ) * wt D * wt e * wt a / log N ^ B_in := by
                        apply (abs_sum_le_sum_abs _ _).trans
                        apply sum_le_sum; intro e he
                        rw [abs_mul]
                        apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound e)).trans
                        apply (abs_sum_le_sum_abs _ _).trans
                        apply sum_le_sum; intro a ha
                        rw [abs_mul]
                        exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound a)).trans
                          (hinner D hD hnz e he a ha)
                    _ ≤ ∑ e ∈ Icc 1 (2 * N), ∑ a ∈ Icc 1 U,
                          4 * (N : ℝ) * wt D * wt e * wt a / log N ^ B_in := by
                        apply (sum_le_sum fun e _ =>
                          sum_le_sum_of_subset_of_nonneg hsub_a (fun a _ _ => by
                            have := wt_nonneg D; have := wt_nonneg e; have := wt_nonneg a
                            positivity)).trans
                        exact sum_le_sum_of_subset_of_nonneg hsub_e (fun e _ _ =>
                          sum_nonneg fun a _ => by
                            have := wt_nonneg D; have := wt_nonneg e; have := wt_nonneg a
                            positivity)
                    _ = (4 * (N : ℝ) / log N ^ B_in) * wt D *
                          (∑ e ∈ Icc 1 (2 * N), wt e) * (∑ a ∈ Icc 1 U, wt a) := by
                        rw [sum_comm]
                        rw [mul_sum]
                        apply sum_congr rfl; intro a _
                        rw [mul_sum, sum_mul]
                        apply sum_congr rfl; intro e _; ring
                exact (mul_le_mul hmuD he_sum (abs_nonneg _) (by unfold tau; positivity)).trans_eq
                  (by ring)
            · rw [if_neg hPD, abs_zero]
              have h1 : 0 ≤ ∑ e ∈ Icc 1 (2 * N), wt e := sum_nonneg fun i _ => wt_nonneg i
              have h2 : 0 ≤ ∑ a ∈ Icc 1 U, wt a := sum_nonneg fun i _ => wt_nonneg i
              have h3 : 0 ≤ tau D ^ K * wt D := mul_nonneg (by unfold tau; positivity) (wt_nonneg D)
              positivity
      _ = (4 * (N : ℝ) / log N ^ B_in) *
            (∑ D ∈ Icc 1 (2 * N), tau D ^ K * wt D) *
            (∑ e ∈ Icc 1 (2 * N), wt e) * (∑ a ∈ Icc 1 U, wt a) := by
            rw [← sum_mul, ← sum_mul, ← mul_sum]
      _ ≤ (4 * (N : ℝ) / log N ^ B_in) *
            (4 * log N) ^ (2 ^ (K + 1)) * (4 * log N) ^ 2 * (4 * log N) ^ 2 := by
            have hD := sum_tau_pow_wt_le K hN1 hlg
            have he := sum_wt_le_four_log_sq hN1 hlg le_rfl
            have ha := sum_wt_le_four_log_sq hN1 hlg (cutU_le_two_mul hN1)
            apply mul_le_mul _ ha (sum_nonneg fun i _ => wt_nonneg i) (by positivity)
            apply mul_le_mul _ he (sum_nonneg fun i _ => wt_nonneg i) (by positivity)
            exact mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) * (N : ℝ) / log N ^ (B + 1) := by
            rw [mul_pow]
            have hp1 : log N ^ B_in = log N ^ (B + 1) * log N ^ (2 ^ (K + 1)) * log N ^ 2 * log N ^ 2 := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            have h4 : (4 : ℝ) ^ (2 ^ (K + 1) + 4) = (4 : ℝ) ^ (2 ^ (K + 1)) * (4 : ℝ) ^ 2 * (4 : ℝ) ^ 2 := by
              rw [← pow_add, ← pow_add]
            rw [hp1, h4]
            field_simp
  apply (mul_le_mul_of_nonneg_right hsum_bd (pow_nonneg hlp.le B)).trans
  rw [pow_succ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hkey := (div_le_iff₀ hc).mp hlc
  have hkey2 : 4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) * ((N : ℝ) * log N ^ B) ≤
      (log N * c) * ((N : ℝ) * log N ^ B) :=
    mul_le_mul_of_nonneg_right hkey (by positivity)
  have hkey3 : log N * c * ((N : ℝ) * log N ^ B) = c * (N : ℝ) * log N ^ (B + 1) := by
    rw [pow_succ]; ring
  have h4eq : 4 * ((4 : ℝ) ^ (2 ^ (K + 1) + 3) * 4) = 4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) := by
    rw [← pow_succ]
  have h4eq2 : 4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) * (N : ℝ) * log N ^ B =
      4 * (4 : ℝ) ^ (2 ^ (K + 1) + 4) * ((N : ℝ) * log N ^ B) := by ring
  rw [h4eq, h4eq2]
  linarith

/-- Unconditional proof of `Scheme23WellFactorable.HighMainTermNegligible`
from `shortSupport w` and `controlled w K`. -/
theorem highMainTerm_negligible_of_controlled (s : Predicates) {K : ℕ}
    {w : ℕ → ℕ → ℝ} (B' : ℕ)
    (hsup : shortSupport w) (hctrl : controlled w K) :
    HighMainTermNegligible s w (fun N => ⌊log N ^ B'⌋₊) := by
  have h := highMainTerm_pred_negligible_of_controlled s B' (fun _ => True) hsup hctrl
  apply actual_negligible_of_agree h
  exact Eventually.of_forall fun N => by simp

/-- Unconditional negligibility of the odd-`D` high main term. -/
theorem highMainTerm_odd_negligible_of_controlled (s : Predicates) {K : ℕ}
    {w : ℕ → ℕ → ℝ} (B' : ℕ)
    (hsup : shortSupport w) (hctrl : controlled w K) :
    negligible (fun N =>
      - ∑ D ∈ Icc 1 (2 * N), if Odd D then high w N D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ ⌊log N ^ B'⌋₊, (μ e : ℝ) *
            ∑ a ∈ cols (actualCut s N).U D, (μ a : ℝ) *
              ∑ b ∈ cols (actualCut s N).U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) := by
  apply actual_negligible_of_agree (highMainTerm_pred_negligible_of_controlled s B' Odd hsup hctrl)
  exact Eventually.of_forall fun N => by
    congr 1; apply sum_congr rfl; intro D _; by_cases h : Odd D <;> simp [h]

/-- `TypeI_high` negligibility from `ShiftedPrimeWFLevel (4 / 7)` with NO
`HighMainTermNegligible` hypothesis (discharged unconditionally above). -/
theorem typeI_high_negligible_of_wf_4_7_uncond_main {s : Predicates} {K : ℕ}
    {w : ℕ → ℕ → ℝ} {δ : ℝ}
    (hδ : 1 / 2500 < δ)
    (hsup : shortSupport w)
    (hctrl : controlled w K)
    (hwf_high : ∀ᶠ N : ℕ in atTop,
      Scheme9.WellFactorable ((2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ)) (toArith (high w N)))
    (hwf_level : ShiftedPrimeWFLevel (4 / 7)) :
    negligible (term (actualCut s) (high w) typeI) :=
  typeI_high_negligible_of_wf_4_7 hδ hsup hctrl hwf_high hwf_level
    (fun B' => highMainTerm_negligible_of_controlled s B' hsup hctrl)

/-- End-to-end conditional finiteness from `ShiftedPrimeWFLevel (4 / 7)` with NO
`HighMainTermNegligible` hypothesis. -/
theorem wf_bridge_prime_finiteness_uncond_main {s : Predicates} {K : ℕ}
    {w : ℕ → ℕ → ℝ} {δ : ℝ}
    (hδ : 1 / 2500 < δ)
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (hctrl : controlled w K)
    (hwf_high : ∀ᶠ N : ℕ in atTop,
      Scheme9.WellFactorable ((2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ)) (toArith (high w N)))
    (hwf_level : ShiftedPrimeWFLevel (4 / 7))
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  wf_bridge_prime_finiteness hδ b ma sup hctrl hwf_high hwf_level
    (fun B' => highMainTerm_negligible_of_controlled s B' sup hctrl) sh g

/-! ## Section 2: Bilinear shifted-prime slice bridge (closing R6-B Obstruction B10) -/

/-- Odd-`D` shifted-prime discrepancy for modulus `D * e * a * b` with `e ∣ D`.
Restricting to `Odd D` reflects `D ∣ companion q = 2q - 1` (always odd) and
prevents the spurious `hits N m = 0` mismatch at even moduli. -/
def shiftedWFErrorTermOdd (N e a b : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ D ∈ Icc 1 (2 * N),
    if Odd D ∧ e ∣ D ∧ D.Coprime (a * b) then
      lam D * (μ D : ℝ) *
        (((hits N (D * e * (a * b))).card : ℝ) - primeMass N / ((D * e * (a * b)).totient : ℝ))
    else 0

/-- Exact equality `convMainE U E0 N u =` odd-`D` restriction (since `hits N m = 0`
whenever `m` is even). -/
theorem convMainE_eq_odd (U E0 N : ℕ) (u : ℕ → ℝ) :
    convMainE U E0 N u =
      - ∑ D ∈ Icc 1 (2 * N), if Odd D then u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ) else 0 := by
  unfold convMainE
  congr 1
  apply sum_congr rfl; intro D _
  by_cases ho : Odd D
  · rw [if_pos ho]
  · rw [if_neg ho]
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro e _
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro a _
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro b _
    have hempty : hits N (D * e * (a * b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hdv : D ∣ companion q :=
        (dvd_mul_right D e).trans ((dvd_mul_right _ _).trans (mem_filter.mp hq).2)
      have hq_pos := (mem_filter.mp (mem_filter.mp hq).1).2.pos
      have hcomp_odd : Odd (companion q) := ⟨q - 1, by unfold companion; omega⟩
      exact ho (hcomp_odd.of_dvd_nat hdv)
    simp [hempty]

/-- Exact decomposition of `convMainE` into its odd-`D` Euler main term and its
odd-`(e, a, b, D)` `shiftedWFErrorTermOdd` sum. -/
theorem convMainE_eq_main_odd_add_err_odd (U E0 N : ℕ) (u : ℕ → ℝ) :
    convMainE U E0 N u =
      (- ∑ D ∈ Icc 1 (2 * N), if Odd D then u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) +
      (- ∑ e ∈ Icc 1 E0, if Odd e then (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b u else 0 else 0) := by
  rw [convMainE_eq_odd]
  have h1 : (- ∑ D ∈ Icc 1 (2 * N), if Odd D then u D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) * ((hits N (D * e * (a * b))).card : ℝ) else 0) =
      (- ∑ D ∈ Icc 1 (2 * N), if Odd D then u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) +
      (- ∑ D ∈ Icc 1 (2 * N), if Odd D then u D * (μ D : ℝ) *
          ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
            ∑ a ∈ cols U D, (μ a : ℝ) *
              ∑ b ∈ cols U D, (μ b : ℝ) *
                (((hits N (D * e * (a * b))).card : ℝ) -
                  primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) := by
    rw [← neg_add, ← sum_add_distrib]
    congr 1; apply sum_congr rfl; intro D _
    by_cases ho : Odd D
    · simp only [if_pos ho]
      rw [← mul_add, ← sum_add_distrib]
      congr 1; apply sum_congr rfl; intro e _
      rw [← mul_add, ← sum_add_distrib]
      congr 1; apply sum_congr rfl; intro a _
      rw [← mul_add, ← sum_add_distrib]
      congr 1; apply sum_congr rfl; intro b _; ring
    · simp [ho]
  rw [h1]; congr 2
  have hre : (∑ D ∈ Icc 1 (2 * N), if Odd D then u D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (((hits N (D * e * (a * b))).card : ℝ) -
                primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) =
      ∑ D ∈ Icc 1 (2 * N), ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
        if Odd D ∧ Odd e ∧ e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D) then
          (μ e : ℝ) * (μ a : ℝ) * (μ b : ℝ) * (u D * (μ D : ℝ) *
            (((hits N (D * e * (a * b))).card : ℝ) -
              primeMass N / ((D * e * (a * b)).totient : ℝ)))
        else 0 := by
    apply sum_congr rfl; intro D hD
    have dp : 0 < D := (mem_Icc.mp hD).1
    by_cases hoD : Odd D
    · rw [if_pos hoD, mul_sum]
      have hD_e : (D.divisors.filter (· ≤ E0)) = (Icc 1 E0).filter (· ∣ D) := by
        ext e; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨hdv, _⟩, hle⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdv dp, hle⟩, hdv⟩
        · rintro ⟨⟨_, hle⟩, hdv⟩; exact ⟨⟨hdv, dp.ne'⟩, hle⟩
      rw [hD_e, sum_filter]
      apply sum_congr rfl; intro e _
      by_cases hed : e ∣ D
      · have hoe : Odd e := hoD.of_dvd_nat hed
        rw [if_pos hed, cols, mul_sum, mul_sum, sum_filter]
        apply sum_congr rfl; intro a _
        by_cases ha : a.Coprime (2 * D)
        · rw [if_pos ha, mul_sum, mul_sum, mul_sum, sum_filter]
          apply sum_congr rfl; intro b _
          by_cases hb : b.Coprime (2 * D)
          · rw [if_pos hb, if_pos ⟨hoD, hoe, hed, ha, hb⟩]; ring
          · rw [if_neg hb, if_neg (fun h => hb h.2.2.2.2)]
        · rw [if_neg ha]
          symm; exact sum_eq_zero fun b _ => if_neg fun h => ha h.2.2.2.1
      · rw [if_neg hed]
        symm; exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => if_neg fun h => hed h.2.2.1
    · rw [if_neg hoD]
      symm
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        if_neg fun h => hoD h.1
  rw [hre, sum_comm]
  apply sum_congr rfl; intro e _
  by_cases hoe : Odd e
  · rw [if_pos hoe, mul_sum]
    calc
      ∑ D ∈ Icc 1 (2 * N), ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
          (if Odd D ∧ Odd e ∧ e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D) then
            (μ e : ℝ) * (μ a : ℝ) * (μ b : ℝ) * (u D * (μ D : ℝ) *
              (((hits N (D * e * (a * b))).card : ℝ) -
                primeMass N / ((D * e * (a * b)).totient : ℝ))) else 0)
          = ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, ∑ D ∈ Icc 1 (2 * N),
              if Odd D ∧ Odd e ∧ e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D) then
                (μ e : ℝ) * (μ a : ℝ) * (μ b : ℝ) * (u D * (μ D : ℝ) *
                  (((hits N (D * e * (a * b))).card : ℝ) -
                    primeMass N / ((D * e * (a * b)).totient : ℝ))) else 0 := by
            rw [sum_comm]; apply sum_congr rfl; intro a _; exact sum_comm
      _ = ∑ a ∈ Icc 1 U, (μ e : ℝ) * ((μ a : ℝ) * ∑ b ∈ Icc 1 U, (μ b : ℝ) *
            if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b u else 0) := by
            apply sum_congr rfl; intro a _
            rw [mul_sum, mul_sum]
            apply sum_congr rfl; intro b _
            by_cases hco : (a * b).Coprime (2 * e)
            · rw [if_pos hco, shiftedWFErrorTermOdd, mul_sum, mul_sum, mul_sum]
              apply sum_congr rfl; intro D _
              by_cases hoD : Odd D
              · by_cases hed : e ∣ D
                · have hiff : (a.Coprime (2 * D) ∧ b.Coprime (2 * D)) ↔ D.Coprime (a * b) := by
                    have h2a : a.Coprime 2 := (Nat.coprime_mul_iff_right.mp
                      (Nat.coprime_mul_iff_left.mp hco).1).1
                    have h2b : b.Coprime 2 := (Nat.coprime_mul_iff_right.mp
                      (Nat.coprime_mul_iff_left.mp hco).2).1
                    constructor
                    · rintro ⟨haD, hbD⟩
                      exact ((Nat.coprime_mul_iff_right.mp haD).2.mul_left
                        (Nat.coprime_mul_iff_right.mp hbD).2).symm
                    · intro hDab
                      exact ⟨Nat.coprime_mul_iff_right.mpr ⟨h2a, (Nat.coprime_mul_iff_right.mp hDab).1.symm⟩,
                             Nat.coprime_mul_iff_right.mpr ⟨h2b, (Nat.coprime_mul_iff_right.mp hDab).2.symm⟩⟩
                  simp only [hoD, hoe, hed, true_and, hiff]
                  by_cases hDab : D.Coprime (a * b)
                  · rw [if_pos hDab, if_pos hDab]; ring
                  · rw [if_neg hDab, if_neg hDab]; ring
                · simp [hoD, hoe, hed]
              · simp [hoD]
            · rw [if_neg hco, mul_zero, mul_zero, mul_zero]
              apply sum_eq_zero; intro D _
              by_cases hc : Odd D ∧ Odd e ∧ e ∣ D ∧ a.Coprime (2 * D) ∧ b.Coprime (2 * D)
              · exfalso; apply hco
                have h2e : (2 * e) ∣ (2 * D) := Nat.mul_dvd_mul_left 2 hc.2.2.1
                exact (hc.2.2.2.1.coprime_dvd_right h2e).mul_left (hc.2.2.2.2.coprime_dvd_right h2e)
              · simp [hc]
  · rw [if_neg hoe]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      if_neg fun h => hoe h.2.1

/-- Explicit unproved analytic number theory predicate (NOT a postulate):
bilinear shifted-prime distribution at level `θ` (aligned directly with Maynard 2020 /
BFI 1986 `(Q1, Q2)` slices) for odd `q0 ≤ (2 * N)^(δ / 2)`, `Q1 * Q2 ≤ (2 * N)^(θ - δ)`,
and `OneBounded` sequences `α, β` supported on `[1, Q1]` and `[1, Q2]`, with NO
`Squarefree D'` restriction on the bilinear convolution `α * β`. -/
def BilinearShiftedPrimeLevel (θ : ℝ) : Prop :=
  ∀ (B : ℕ) (δ : ℝ), 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Q1 Q2 : ℝ) (q0 : ℕ) (α β : ArithmeticFunction ℝ),
        1 ≤ Q1 → 1 ≤ Q2 → 1 ≤ q0 → Odd q0 →
        (q0 : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) →
        Q1 * Q2 ≤ (2 * (N : ℝ)) ^ (θ - δ) →
        Scheme9.Supported Q1 α → Scheme9.Supported Q2 β →
        Scheme9.OneBounded α → Scheme9.OneBounded β →
        |∑ D' ∈ Icc 1 (2 * N),
          if Odd D' ∧ D'.Coprime q0 then
            ((α * β) D') *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0| ≤
          C * (N : ℝ) / ((q0 : ℝ) * log N ^ B)

/-- Optional squarefree-`D'` bilinear predicate (matches `e_div_wf_split` with zero `d > 1`
Möbius-inversion terms). -/
def BilinearShiftedPrimeLevelSqf (θ : ℝ) : Prop :=
  ∀ (B : ℕ) (δ : ℝ), 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Q1 Q2 : ℝ) (q0 : ℕ) (α β : ArithmeticFunction ℝ),
        1 ≤ Q1 → 1 ≤ Q2 → 1 ≤ q0 → Odd q0 →
        (q0 : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) →
        Q1 * Q2 ≤ (2 * (N : ℝ)) ^ (θ - δ) →
        Scheme9.Supported Q1 α → Scheme9.Supported Q2 β →
        Scheme9.OneBounded α → Scheme9.OneBounded β →
        |∑ D' ∈ Icc 1 (2 * N),
          if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
            ((α * β) D') *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0| ≤
          C * (N : ℝ) / ((q0 : ℝ) * log N ^ B)

theorem sliceFactor_supported {Q : ℝ} {e1 e2 : ℕ} {α : ArithmeticFunction ℝ}
    (he1 : 1 ≤ e1) (hα : Scheme9.Supported Q α) :
    Scheme9.Supported (Q / (e1 : ℝ)) (sliceFactor e1 e2 α) := by
  intro r hr
  have hne : α (e1 * r) ≠ 0 := by
    intro hz; apply hr; unfold sliceFactor; simp [hz]
  have hle : ((e1 * r : ℕ) : ℝ) ≤ Q := hα (e1 * r) hne
  rw [Nat.cast_mul] at hle
  exact (le_div_iff₀' (by exact_mod_cast he1 : (0 : ℝ) < (e1 : ℝ))).mpr hle

theorem sliceFactor_oneBounded {e1 e2 : ℕ} {α : ArithmeticFunction ℝ}
    (hα : Scheme9.OneBounded α) :
    Scheme9.OneBounded (sliceFactor e1 e2 α) := by
  intro r
  change ‖if e2.Coprime r then α (e1 * r) else 0‖ ≤ 1
  split_ifs
  · exact hα (e1 * r)
  · simp

theorem mulMoebius_supported {Q : ℝ} {α : ArithmeticFunction ℝ}
    (hα : Scheme9.Supported Q α) :
    Scheme9.Supported Q (mulMoebius α) := by
  intro r hr
  apply hα r; intro hz; apply hr
  change α r * (μ r : ℝ) = 0; simp [hz]

theorem mulMoebius_oneBounded {α : ArithmeticFunction ℝ}
    (hα : Scheme9.OneBounded α) :
    Scheme9.OneBounded (mulMoebius α) := by
  intro r
  change |α r * (μ r : ℝ)| ≤ 1
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mu_bound r)).trans
    (by simpa [Real.norm_eq_abs] using hα r)

/-- Pointwise bound on `|(α * β) n| ≤ tau n` for `OneBounded` factors. -/
theorem oneBounded_mul_abs_le_tau {α β : ArithmeticFunction ℝ}
    (hα : Scheme9.OneBounded α) (hβ : Scheme9.OneBounded β) (n : ℕ) :
    |(α * β) n| ≤ tau n := by
  rw [ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    ∑ x ∈ n.divisorsAntidiagonal, |α x.1 * β x.2|
        ≤ ∑ _x ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
          apply sum_le_sum; intro x _
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using hα x.1)).trans
            (by simpa [Real.norm_eq_abs] using hβ x.2)
    _ = (n.divisorsAntidiagonal.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ = tau n := by
          unfold tau
          have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
            by_cases hn0 : n = 0
            · subst hn0; simp
            · refine card_bij (fun x _ => x.1) ?_ ?_ ?_
              · intro x hx
                have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
                exact Nat.mem_divisors.mpr ⟨⟨x.2, hmul.symm⟩, hn0⟩
              · intro x hx y hy heq
                have hx1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
                have hy1 := (Nat.mem_divisorsAntidiagonal.mp hy).1
                have hxp : 0 < x.1 := Nat.pos_of_mul_pos_right (hx1.symm ▸ Nat.pos_of_ne_zero hn0)
                have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hxp (by rw [← heq] at hy1; exact hx1.trans hy1.symm)
                exact Prod.ext heq h2
              · intro a ha
                obtain ⟨b, hb⟩ := (Nat.mem_divisors.mp ha).1
                exact ⟨(a, b), Nat.mem_divisorsAntidiagonal.mpr ⟨hb.symm, hn0⟩, rfl⟩
          exact_mod_cast hcard

/-- Clean squarefree-`D'` slice decomposition of `shiftedWFErrorTermOdd` via
`e_div_wf_split`. -/
theorem shiftedWFErrorTermOdd_eq_sqf_sum {N e a b : ℕ} {Q1 Q2 : ℝ}
    {lam : ℕ → ℝ} {α β : ArithmeticFunction ℝ}
    (he : 1 ≤ e) (hsqe : Squarefree e) (hoe : Odd e)
    (hco : (a * b).Coprime (2 * e)) (hQ1 : 1 ≤ Q1) (_hQ2 : 1 ≤ Q2)
    (hQle : Q1 * Q2 ≤ 2 * (N : ℝ))
    (hαs : Scheme9.Supported Q1 α) (hβs : Scheme9.Supported Q2 β)
    (hlam : ∀ n : ℕ, Squarefree n → toArith lam n = (α * β) n) :
    shiftedWFErrorTermOdd N e a b lam =
      (μ e : ℝ) * ∑ e1 ∈ e.divisors,
        ∑ D' ∈ Icc 1 (2 * N),
          if Odd D' ∧ Squarefree D' ∧ D'.Coprime (e ^ 2 * (a * b)) then
            ((mulMoebius (sliceFactor e1 (e / e1) α) *
              mulMoebius (sliceFactor (e / e1) e1 β)) D') *
              (((hits N (D' * (e ^ 2 * (a * b)))).card : ℝ) -
                primeMass N / ((D' * (e ^ 2 * (a * b))).totient : ℝ))
          else 0 := by
  set q0 := e ^ 2 * (a * b)
  have hab_co_e : (a * b).Coprime e := (Nat.coprime_mul_iff_right.mp hco).2
  have hconv_eq (D' : ℕ) (hsqD' : Squarefree D') (hco_e : e.Coprime D') :
      (∑ e1 ∈ e.divisors,
        (mulMoebius (sliceFactor e1 (e / e1) α) *
          mulMoebius (sliceFactor (e / e1) e1 β)) D') =
      ((α * β) (e * D')) * (μ D' : ℝ) := by
    rw [e_div_wf_split hsqe hco_e hsqD', sum_mul]
    apply sum_congr rfl; intro e1 _
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_mul]
    apply sum_congr rfl; intro y hy
    have hmul : y.1 * y.2 = D' := (Nat.mem_divisorsAntidiagonal.mp hy).1
    have hcy := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hsqD')
    have hmu : (μ D' : ℝ) = (μ y.1 : ℝ) * (μ y.2 : ℝ) := by
      rw [← hmul, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hcy]
    change _ * (μ y.1 : ℝ) * (_ * (μ y.2 : ℝ)) = _ * _ * (μ D' : ℝ)
    rw [hmu]; ring
  have hrew : (μ e : ℝ) * ∑ e1 ∈ e.divisors,
        ∑ D' ∈ Icc 1 (2 * N),
          (if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
            ((mulMoebius (sliceFactor e1 (e / e1) α) *
              mulMoebius (sliceFactor (e / e1) e1 β)) D') *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0) =
      ∑ D' ∈ Icc 1 (2 * N),
        if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
          (μ e : ℝ) * ((α * β) (e * D') * (μ D' : ℝ)) *
            (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
        else 0 := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl; intro D' _
    by_cases hc : Odd D' ∧ Squarefree D' ∧ D'.Coprime q0
    · simp only [if_pos hc]
      have hco_e : e.Coprime D' :=
        ((Nat.coprime_mul_iff_right.mp hc.2.2).1.coprime_dvd_right
          (dvd_pow_self e (by decide : 2 ≠ 0))).symm
      rw [← sum_mul, hconv_eq D' hc.2.1 hco_e]; ring
    · simp [hc]
  rw [hrew]
  have hsub : Icc 1 (2 * N / e) ⊆ Icc 1 (2 * N) := Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [← sum_subset hsub]
  · unfold shiftedWFErrorTermOdd
    rw [← sum_filter (p := fun D => Odd D ∧ e ∣ D ∧ D.Coprime (a * b))]
    have hkill_sqf : ∑ D ∈ (Icc 1 (2 * N)).filter (fun D => Odd D ∧ e ∣ D ∧ D.Coprime (a * b)),
        lam D * (μ D : ℝ) *
          (((hits N (D * e * (a * b))).card : ℝ) - primeMass N / ((D * e * (a * b)).totient : ℝ)) =
      ∑ D ∈ (Icc 1 (2 * N)).filter (fun D => Odd D ∧ Squarefree D ∧ e ∣ D ∧ D.Coprime (a * b)),
        lam D * (μ D : ℝ) *
          (((hits N (D * e * (a * b))).card : ℝ) - primeMass N / ((D * e * (a * b)).totient : ℝ)) := by
      symm
      apply sum_subset
      · intro D hD; have hm := mem_filter.mp hD; exact mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.2⟩
      · intro D hD hnD
        have hm := mem_filter.mp hD
        have hnsq : ¬Squarefree D := fun hs => hnD (mem_filter.mpr ⟨hm.1, hm.2.1, hs, hm.2.2⟩)
        simp [moebius_eq_zero_of_not_squarefree hnsq]
    rw [hkill_sqf]
    have hfilt_rhs : (∑ D' ∈ Icc 1 (2 * N / e),
          if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
            (μ e : ℝ) * ((α * β) (e * D') * (μ D' : ℝ)) *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0) =
        ∑ D' ∈ (Icc 1 (2 * N / e)).filter (fun D' => Odd D' ∧ Squarefree D' ∧ D'.Coprime q0),
          (μ e : ℝ) * ((α * β) (e * D') * (μ D' : ℝ)) *
            (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ)) :=
      (sum_filter _ _).symm
    rw [hfilt_rhs]
    refine (sum_bij (fun D' _ => e * D') ?_ ?_ ?_ ?_).symm
    · intro D' hD'
      have hm := mem_filter.mp hD'
      have hr := mem_Icc.mp hm.1
      have hle : e * D' ≤ 2 * N := by
        have := (Nat.le_div_iff_mul_le he).mp hr.2; rwa [mul_comm] at this
      have hco_e : e.Coprime D' :=
        ((Nat.coprime_mul_iff_right.mp hm.2.2.2).1.coprime_dvd_right
          (dvd_pow_self e (by decide : 2 ≠ 0))).symm
      have hD'ab : D'.Coprime (a * b) := (Nat.coprime_mul_iff_right.mp hm.2.2.2).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos he hr.1, hle⟩,
        hoe.mul hm.2.1, (Nat.squarefree_mul hco_e).mpr ⟨hsqe, hm.2.2.1⟩,
        dvd_mul_right e D', hab_co_e.symm.mul_left hD'ab⟩
    · intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left he h
    · intro D hD
      have hm := mem_filter.mp hD
      obtain ⟨D', rfl⟩ := hm.2.2.2.1
      have hr := mem_Icc.mp hm.1
      have hD'o : Odd D' := hm.2.1.of_dvd_nat (dvd_mul_left D' e)
      have hco_e : e.Coprime D' := Nat.coprime_of_squarefree_mul hm.2.2.1
      have hsqD' : Squarefree D' := hm.2.2.1.squarefree_of_dvd (dvd_mul_left D' e)
      have hD'ab : D'.Coprime (a * b) := (Nat.coprime_mul_iff_left.mp hm.2.2.2.2).2
      have hD'le : D' ≤ 2 * N / e := (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; exact hr.2)
      have hD'q0 : D'.Coprime q0 :=
        Nat.coprime_mul_iff_right.mpr ⟨hco_e.symm.pow_right 2, hD'ab⟩
      exact ⟨D', mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hr.1, hD'le⟩,
        hD'o, hsqD', hD'q0⟩, rfl⟩
    · intro D' hD'
      have hm := mem_filter.mp hD'
      have hco_e : e.Coprime D' :=
        ((Nat.coprime_mul_iff_right.mp hm.2.2.2).1.coprime_dvd_right
          (dvd_pow_self e (by decide : 2 ≠ 0))).symm
      have hsq_eD' : Squarefree (e * D') := (Nat.squarefree_mul hco_e).mpr ⟨hsqe, hm.2.2.1⟩
      have hne0 : e * D' ≠ 0 := hsq_eD'.ne_zero
      have hlam_D : lam (e * D') = (α * β) (e * D') := by
        simpa [toArith, hne0] using hlam (e * D') hsq_eD'
      have hmu : (μ (e * D') : ℝ) = (μ e : ℝ) * (μ D' : ℝ) := by
        rw [← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hco_e]
      have hm_eq : (e * D') * e * (a * b) = D' * q0 := by unfold q0; ring
      rw [hlam_D, hmu, hm_eq]; ring
  · intro D' hD' hnD'
    by_cases hc : Odd D' ∧ Squarefree D' ∧ D'.Coprime q0
    · rw [if_pos hc]
      have hgt : 2 * N / e < D' := by
        have hr := mem_Icc.mp hD'
        exact lt_of_not_ge fun hle => hnD' (mem_Icc.mpr ⟨hr.1, hle⟩)
      have hlt_eD : 2 * N < e * D' := by
        have h1 : 2 * N < e * (2 * N / e + 1) := Nat.lt_mul_div_succ (2 * N) he
        have h2 : e * (2 * N / e + 1) ≤ e * D' := Nat.mul_le_mul_left e hgt
        omega
      have hαβ0 : (α * β) (e * D') = 0 := by
        rw [ArithmeticFunction.mul_apply]
        apply sum_eq_zero; intro y hy
        have hprod : y.1 * y.2 = e * D' := (Nat.mem_divisorsAntidiagonal.mp hy).1
        by_cases h1 : (y.1 : ℝ) ≤ Q1
        · have h2 : Q2 < (y.2 : ℝ) := by
            by_contra hle; push Not at hle
            have hpr : (y.1 : ℝ) * (y.2 : ℝ) ≤ Q1 * Q2 :=
              mul_le_mul h1 hle (Nat.cast_nonneg _) (by linarith)
            have hgt_r : (2 : ℝ) * N < (y.1 : ℝ) * (y.2 : ℝ) := by
              rw [← Nat.cast_mul, hprod]; exact_mod_cast hlt_eD
            linarith
          exact mul_eq_zero_of_right _ (by by_contra hne; exact h2.not_ge (hβs y.2 hne))
        · exact mul_eq_zero_of_left (by by_contra hne; exact h1 (hαs y.1 hne)) _
      simp [hαβ0]
    · simp [hc]

/-- Pointwise slice-support vanishing when `Q < e1`. -/
theorem sliceFactor_eq_zero_of_lt {Q : ℝ} {e1 e2 : ℕ} {α : ArithmeticFunction ℝ}
    (he1 : 1 ≤ e1) (hα : Scheme9.Supported Q α) (hlt : Q < (e1 : ℝ)) :
    sliceFactor e1 e2 α = 0 := by
  ext r
  by_cases hr0 : r = 0
  · simp [hr0]
  have hle : Q / (e1 : ℝ) < 1 := (div_lt_one (by exact_mod_cast he1 : (0 : ℝ) < e1)).mpr hlt
  by_contra hne
  have hb := sliceFactor_supported he1 hα r hne
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
  linarith

/-- Pointwise shifted-slice bound from `BilinearShiftedPrimeLevelSqf`:
exact `τ(e)` factor with zero `d > 1` Möbius-inversion terms. -/
theorem bilinear_sqf_implies_shiftedWFErrorTermOdd_tau {θ : ℝ} (hθ : θ ≤ 1)
    (hbil : BilinearShiftedPrimeLevelSqf θ) :
    ∀ (B : ℕ) (δ : ℝ), 0 < δ → δ < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (lam : ℕ → ℝ) (e a b : ℕ),
          1 ≤ e → 1 ≤ a → 1 ≤ b → Odd e →
          (a * b).Coprime (2 * e) →
          (e : ℝ) ^ 2 * ((a * b : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) →
          Scheme9.WellFactorable ((2 * (N : ℝ)) ^ (θ - δ)) (toArith lam) →
          |shiftedWFErrorTermOdd N e a b lam| ≤
            C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ B) := by
  intro B δ hδ hδ_lt
  obtain ⟨C, hC, hbd⟩ := hbil B δ hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbd, eventually_ge_atTop 2] with N hbdN hN lam e a b he ha hb hoe hco hq0_bd hwf
  by_cases hsqe : Squarefree e
  · have hQ_le_2N : (2 * (N : ℝ)) ^ (θ - δ) ≤ 2 * (N : ℝ) :=
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2 * N by omega))
        (by linarith)).trans_eq (rpow_one _)
    have hQ1 : 1 ≤ (2 * (N : ℝ)) ^ (θ - δ) :=
      one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) (by linarith)
    obtain ⟨α, β, hαs, hβs, hαb, hβb, hlam_eq⟩ :=
      hwf 1 ((2 * (N : ℝ)) ^ (θ - δ)) le_rfl hQ1 (one_mul _)
    have h2a : Odd a := Nat.coprime_two_right.mp
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hco).1).1
    have h2b : Odd b := Nat.coprime_two_right.mp
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hco).2).1
    set q0 := e ^ 2 * (a * b)
    have hq0_pos : 1 ≤ q0 := Nat.mul_pos (pow_pos he 2) (Nat.mul_pos ha hb)
    have hq0_odd : Odd q0 := (hoe.pow).mul (h2a.mul h2b)
    have hq0_r : (q0 : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) := by
      simpa [q0, Nat.cast_mul, Nat.cast_pow] using hq0_bd
    rw [shiftedWFErrorTermOdd_eq_sqf_sum he hsqe hoe hco le_rfl hQ1
      (by rwa [one_mul]) hαs hβs hlam_eq, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound e)).trans
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      ∑ e1 ∈ e.divisors, |∑ D' ∈ Icc 1 (2 * N),
          if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
            ((mulMoebius (sliceFactor e1 (e / e1) α) *
              mulMoebius (sliceFactor (e / e1) e1 β)) D') *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0|
          ≤ ∑ _e1 ∈ e.divisors, C * (N : ℝ) / ((q0 : ℝ) * log N ^ B) := by
            apply sum_le_sum; intro e1 he1
            have he1d : e1 ∣ e := (Nat.mem_divisors.mp he1).1
            have he1p : 1 ≤ e1 := Nat.pos_of_dvd_of_pos he1d he
            set e2 := e / e1
            have he2p : 1 ≤ e2 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd he1d) he
            by_cases h1 : (e1 : ℝ) ≤ 1
            · by_cases h2 : (e2 : ℝ) ≤ (2 * (N : ℝ)) ^ (θ - δ)
              · have hQ1' : 1 ≤ 1 / (e1 : ℝ) := (one_le_div (by exact_mod_cast he1p)).mpr h1
                have hQ2' : 1 ≤ (2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ) :=
                  (one_le_div (by exact_mod_cast he2p)).mpr h2
                have hprod_le : (1 / (e1 : ℝ)) * ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) ≤
                    (2 * (N : ℝ)) ^ (θ - δ) := by
                  have h1e : 1 / (e1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast he1p) (by positivity)
                  have h2e : (2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ) ≤ (2 * (N : ℝ)) ^ (θ - δ) :=
                    div_le_self (by positivity) (by exact_mod_cast he2p)
                  exact (mul_le_mul h1e h2e (by positivity) (by positivity)).trans_eq (one_mul _)
                exact hbdN (1 / (e1 : ℝ)) ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) q0
                  (mulMoebius (sliceFactor e1 e2 α)) (mulMoebius (sliceFactor e2 e1 β))
                  hQ1' hQ2' hq0_pos hq0_odd hq0_r hprod_le
                  (mulMoebius_supported (sliceFactor_supported he1p hαs))
                  (mulMoebius_supported (sliceFactor_supported he2p hβs))
                  (mulMoebius_oneBounded (sliceFactor_oneBounded hαb))
                  (mulMoebius_oneBounded (sliceFactor_oneBounded hβb))
              · have hz := sliceFactor_eq_zero_of_lt (e2 := e1) he2p hβs (lt_of_not_ge h2)
                have hzero_f : mulMoebius (sliceFactor e2 e1 β) = 0 := by
                  ext r; simp [mulMoebius, hz]
                rw [hzero_f, mul_zero]; simp only [ArithmeticFunction.zero_apply, zero_mul, ite_self,
                  sum_const_zero, abs_zero]
                have : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
                positivity
            · have hz := sliceFactor_eq_zero_of_lt (e2 := e2) he1p hαs (lt_of_not_ge h1)
              have hzero_f : mulMoebius (sliceFactor e1 e2 α) = 0 := by
                ext r; simp [mulMoebius, hz]
              rw [hzero_f, zero_mul]; simp only [ArithmeticFunction.zero_apply, zero_mul, ite_self,
                sum_const_zero, abs_zero]
              have : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
              positivity
      _ = C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ B) := by
            rw [sum_const, nsmul_eq_mul]
            unfold tau q0; push_cast; ring
  · have hzero : shiftedWFErrorTermOdd N e a b lam = 0 := by
      unfold shiftedWFErrorTermOdd
      apply sum_eq_zero; intro D _
      by_cases hc : Odd D ∧ e ∣ D ∧ D.Coprime (a * b)
      · have hnsqD : ¬Squarefree D := fun hs => hsqe (hs.squarefree_of_dvd hc.2.1)
        simp [hc, moebius_eq_zero_of_not_squarefree hnsqD]
      · simp [hc]
    rw [hzero, abs_zero]
    have : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    unfold tau; positivity

/-- Exact bilinear-plus-tail bound on `shiftedWFErrorTermOdd` from the UNRESTRICTED
`BilinearShiftedPrimeLevel θ` predicate (NO `Squarefree D'` restriction!).
For any cutoff `E1 ≥ 1` with `E1^2 * e^2 * a * b ≤ (2N)^{δ/2}` and `tau d ^ 2 ≤ d^{1/2}`
on `(E1, 2N]`, we get the `τ(e) / (e^2 * a * b * log N ^ B)` bilinear main bound
plus the explicit `1 / √E1` non-squarefree `d > E1` tail. -/
theorem bilinear_implies_shiftedWFErrorTermOdd_bound {θ : ℝ} (hθ : θ ≤ 1)
    (hbil : BilinearShiftedPrimeLevel θ) :
    ∀ (B : ℕ) (δ : ℝ), 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (lam : ℕ → ℝ) (e a b E1 : ℕ),
          1 ≤ e → 1 ≤ a → 1 ≤ b → 1 ≤ E1 → Odd e →
          (a * b).Coprime (2 * e) →
          (E1 : ℝ) ^ 2 * (e : ℝ) ^ 2 * ((a * b : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) →
          (∀ d ∈ Icc (E1 + 1) (2 * N), tau d ^ 2 ≤ (d : ℝ) ^ ((1 : ℝ) / 2)) →
          1 ≤ (2 * (N : ℝ)) ^ (θ - δ) →
          Scheme9.WellFactorable ((2 * (N : ℝ)) ^ (θ - δ)) (toArith lam) →
          |shiftedWFErrorTermOdd N e a b lam| ≤
            2 * C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ B) +
            12 * (N : ℝ) / Real.sqrt E1 * (tau e * wt (e ^ 2) * wt a * wt b) *
              (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
  intro B δ hδ
  obtain ⟨C, hC, hbd⟩ := hbil B δ hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbd, eventually_ge_atTop 2] with N hbdN hN lam e a b E1
    he ha hb hE1 hoe hco hq0_bd htau_d hQ1 hwf
  have hN1 : 1 ≤ N := by omega
  have hlg_nn : 0 ≤ log N := log_nonneg (by exact_mod_cast hN1)
  by_cases hsqe : Squarefree e
  · have hQ_le_2N : (2 * (N : ℝ)) ^ (θ - δ) ≤ 2 * (N : ℝ) :=
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2 * N by omega))
        (by linarith)).trans_eq (rpow_one _)
    obtain ⟨α, β, hαs, hβs, hαb, hβb, hlam_eq⟩ :=
      hwf 1 ((2 * (N : ℝ)) ^ (θ - δ)) le_rfl hQ1 (one_mul _)
    have h2a : Odd a := Nat.coprime_two_right.mp
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hco).1).1
    have h2b : Odd b := Nat.coprime_two_right.mp
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hco).2).1
    set q0 := e ^ 2 * (a * b)
    have hq0_pos : 1 ≤ q0 := Nat.mul_pos (pow_pos he 2) (Nat.mul_pos ha hb)
    have hq0_odd : Odd q0 := (hoe.pow).mul (h2a.mul h2b)
    -- Step 1: apply `shiftedWFErrorTermOdd_eq_sqf_sum`
    rw [shiftedWFErrorTermOdd_eq_sqf_sum he hsqe hoe hco le_rfl hQ1
      (by rwa [one_mul]) hαs hβs hlam_eq, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound e)).trans
    -- Step 2: rewrite each `e1`-slice with `mul_moebius_eq_sum_d`
    have hslice_bd (e1 : ℕ) (he1 : e1 ∈ e.divisors) :
        |∑ D' ∈ Icc 1 (2 * N),
          if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
            ((mulMoebius (sliceFactor e1 (e / e1) α) *
              mulMoebius (sliceFactor (e / e1) e1 β)) D') *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0| ≤
        2 * C * (N : ℝ) / ((q0 : ℝ) * log N ^ B) +
        12 * (N : ℝ) / Real.sqrt E1 * (wt (e ^ 2) * wt a * wt b) *
          (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
      have he1d : e1 ∣ e := (Nat.mem_divisors.mp he1).1
      have he1p : 1 ≤ e1 := Nat.pos_of_dvd_of_pos he1d he
      set e2 := e / e1
      have he2p : 1 ≤ e2 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd he1d) he
      set α1 := sliceFactor e1 e2 α
      set β1 := sliceFactor e2 e1 β
      have hα1b : Scheme9.OneBounded α1 := sliceFactor_oneBounded hαb
      have hβ1b : Scheme9.OneBounded β1 := sliceFactor_oneBounded hβb
      have hα1s : Scheme9.Supported (1 / (e1 : ℝ)) α1 := sliceFactor_supported he1p hαs
      have hβ1s : Scheme9.Supported ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) β1 :=
        sliceFactor_supported he2p hβs
      -- On `Squarefree D'`, `(mulMoebius α1 * mulMoebius β1) D' = ((α1 * β1) D') * (μ D' : ℝ)`
      have hsq_eq : (∑ D' ∈ Icc 1 (2 * N),
            if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
              ((mulMoebius α1 * mulMoebius β1) D') *
                (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
            else 0) =
          ∑ D' ∈ Icc 1 (2 * N),
            if Odd D' ∧ D'.Coprime q0 then
              (((α1 * β1) D') * (μ D' : ℝ)) *
                (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
            else 0 := by
        apply sum_congr rfl; intro D' _
        by_cases h1 : Odd D' ∧ D'.Coprime q0
        · by_cases hsq : Squarefree D'
          · rw [if_pos ⟨h1.1, hsq, h1.2⟩, if_pos h1]
            congr 1
            rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_mul]
            apply sum_congr rfl; intro y hy
            have hmul : y.1 * y.2 = D' := (Nat.mem_divisorsAntidiagonal.mp hy).1
            have hcy := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hsq)
            have hmu : (μ D' : ℝ) = (μ y.1 : ℝ) * (μ y.2 : ℝ) := by
              rw [← hmul, ← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hcy]
            change α1 y.1 * (μ y.1 : ℝ) * (β1 y.2 * (μ y.2 : ℝ)) = α1 y.1 * β1 y.2 * (μ D' : ℝ)
            rw [hmu]; ring
          · rw [if_neg (fun h => hsq h.2.1), if_pos h1]
            simp [moebius_eq_zero_of_not_squarefree hsq]
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg h1]
      rw [hsq_eq]
      -- Apply `mul_moebius_eq_sum_d` and swap `(D', d) ↦ (d, D'')` with `D' = d^2 * D''`
      have hswap : (∑ D' ∈ Icc 1 (2 * N),
            if Odd D' ∧ D'.Coprime q0 then
              (((α1 * β1) D') * (μ D' : ℝ)) *
                (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
            else 0) =
          ∑ d ∈ Icc 1 (2 * N), if Odd d ∧ d.Coprime q0 then (μ d : ℝ) *
            ∑ D'' ∈ Icc 1 (2 * N),
              if Odd D'' ∧ D''.Coprime (d ^ 2 * q0) then
                ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                  (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                    primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))
              else 0 else 0 := by
        have hstep1 : (∑ D' ∈ Icc 1 (2 * N),
              if Odd D' ∧ D'.Coprime q0 then
                (((α1 * β1) D') * (μ D' : ℝ)) *
                  (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
              else 0) =
            ∑ D' ∈ Icc 1 (2 * N), ∑ d ∈ Icc 1 (2 * N),
              if Odd D' ∧ D'.Coprime q0 ∧ d ^ 2 ∣ D' then
                (μ d : ℝ) *
                  ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) (D' / d ^ 2)) *
                  (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
              else 0 := by
          apply sum_congr rfl; intro D' hD'
          have hDp : 0 < D' := (mem_Icc.mp hD').1
          by_cases hc : Odd D' ∧ D'.Coprime q0
          · rw [if_pos hc, mul_moebius_eq_sum_d α1 β1 D', sum_mul]
            have hfilt_eq : D'.divisors.filter (fun d => d ^ 2 ∣ D') =
                (Icc 1 (2 * N)).filter (fun d => d ^ 2 ∣ D') := by
              ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
              constructor
              · rintro ⟨⟨hdv, _⟩, hd2⟩
                exact ⟨⟨Nat.pos_of_dvd_of_pos hdv hDp,
                  (Nat.le_of_dvd hDp hdv).trans (mem_Icc.mp hD').2⟩, hd2⟩
              · rintro ⟨⟨hdp, _⟩, hd2⟩
                exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hd2, hDp.ne'⟩, hd2⟩
            rw [hfilt_eq, sum_filter]
            apply sum_congr rfl; intro d _
            by_cases hd2 : d ^ 2 ∣ D'
            · simp [hc, hd2]
            · simp [hc, hd2]
          · rw [if_neg hc]; symm
            exact sum_eq_zero fun d _ => if_neg fun h => hc ⟨h.1, h.2.1⟩
        rw [hstep1, sum_comm]
        apply sum_congr rfl; intro d hd
        have hdp : 1 ≤ d := (mem_Icc.mp hd).1
        by_cases hcd : Odd d ∧ d.Coprime q0
        · rw [if_pos hcd, mul_sum]
          have hsub_d : Icc 1 (2 * N / d ^ 2) ⊆ Icc 1 (2 * N) :=
            Icc_subset_Icc_right (Nat.div_le_self _ _)
          have hkill_big : ∀ D'' ∈ Icc 1 (2 * N), D'' ∉ Icc 1 (2 * N / d ^ 2) →
              (μ d : ℝ) *
                (if Odd D'' ∧ D''.Coprime (d ^ 2 * q0) then
                  ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                    (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                      primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))
                else 0) = 0 := by
            intro D'' hD'' hnD''
            have hgt : 2 * N / d ^ 2 < D'' :=
              lt_of_not_ge fun hle => hnD'' (mem_Icc.mpr ⟨(mem_Icc.mp hD'').1, hle⟩)
            have hlt_prod : 2 * N < d ^ 2 * D'' := by
              have h1 : 2 * N < d ^ 2 * (2 * N / d ^ 2 + 1) :=
                Nat.lt_mul_div_succ (2 * N) (pow_pos hdp 2)
              have h2 : d ^ 2 * (2 * N / d ^ 2 + 1) ≤ d ^ 2 * D'' :=
                Nat.mul_le_mul_left (d ^ 2) hgt
              exact lt_of_lt_of_le h1 h2
            have hzero_conv : (mulMoebius (shiftCoprime d α1) *
                mulMoebius (shiftCoprime d β1)) D'' = 0 := by
              rw [ArithmeticFunction.mul_apply]
              apply sum_eq_zero; intro y hy
              have hym : y.1 * y.2 = D'' := (Nat.mem_divisorsAntidiagonal.mp hy).1
              by_cases h1 : (y.1 : ℝ) ≤ (1 / (e1 : ℝ)) / (d : ℝ)
              · have h2 : ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ) < (y.2 : ℝ) := by
                  by_contra hle; push Not at hle
                  have hpr : (y.1 : ℝ) * (y.2 : ℝ) ≤
                      ((1 / (e1 : ℝ)) / (d : ℝ)) * (((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ)) :=
                    mul_le_mul h1 hle (Nat.cast_nonneg _) (by positivity)
                  have he12 : (e1 : ℝ) * (e2 : ℝ) = (e : ℝ) := by exact_mod_cast Nat.mul_div_cancel' he1d
                  have hpr2 : (d : ℝ) ^ 2 * (D'' : ℝ) ≤ (2 * (N : ℝ)) ^ (θ - δ) := by
                    have hmul_eq : (d : ℝ) ^ 2 * (y.1 : ℝ) * (y.2 : ℝ) = (d : ℝ) ^ 2 * (D'' : ℝ) := by
                      rw [mul_assoc, ← Nat.cast_mul, hym]
                    have hbd2 : ((1 / (e1 : ℝ)) / (d : ℝ)) *
                        (((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ)) =
                        (2 * (N : ℝ)) ^ (θ - δ) / ((e : ℝ) * (d : ℝ) ^ 2) := by
                      rw [← he12]; field_simp
                    rw [hbd2] at hpr
                    have hle_e : (2 * (N : ℝ)) ^ (θ - δ) / (e : ℝ) ≤ (2 * (N : ℝ)) ^ (θ - δ) :=
                      div_le_self (by positivity) (by exact_mod_cast he)
                    have hmul_d := mul_le_mul_of_nonneg_left hpr (show 0 ≤ (d : ℝ) ^ 2 by positivity)
                    have hdp2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
                    have heq_r : (d : ℝ) ^ 2 * ((2 * (N : ℝ)) ^ (θ - δ) / ((e : ℝ) * (d : ℝ) ^ 2)) =
                        (2 * (N : ℝ)) ^ (θ - δ) / (e : ℝ) := by field_simp
                    linarith
                  have hlt_r : (2 : ℝ) * N < (d : ℝ) ^ 2 * (D'' : ℝ) := by
                    exact_mod_cast hlt_prod
                  linarith
                have hb0 : mulMoebius (shiftCoprime d β1) y.2 = 0 := by
                  by_contra hne
                  exact h2.not_ge (supported_shiftCoprime_mulMoebius hdp hβ1s y.2 hne)
                simp [hb0]
              · have ha0 : mulMoebius (shiftCoprime d α1) y.1 = 0 := by
                  by_contra hne
                  exact h1 (supported_shiftCoprime_mulMoebius hdp hα1s y.1 hne)
                simp [ha0]
            split_ifs <;> simp [hzero_conv]
          rw [← sum_subset hsub_d hkill_big]
          rw [← sum_filter (p := fun D' => Odd D' ∧ D'.Coprime q0 ∧ d ^ 2 ∣ D')]
          have hfilt_d : (∑ D'' ∈ Icc 1 (2 * N / d ^ 2),
                (μ d : ℝ) *
                  (if Odd D'' ∧ D''.Coprime (d ^ 2 * q0) then
                    ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                      (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                        primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))
                  else 0)) =
              ∑ D'' ∈ (Icc 1 (2 * N / d ^ 2)).filter
                (fun D'' => Odd D'' ∧ D''.Coprime (d ^ 2 * q0)),
                (μ d : ℝ) *
                  (((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                    (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                      primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))) := by
            rw [sum_filter]; apply sum_congr rfl; intro D'' _
            by_cases h : Odd D'' ∧ D''.Coprime (d ^ 2 * q0) <;> simp [h]
          rw [hfilt_d]
          have hadd_co : (∑ D'' ∈ (Icc 1 (2 * N / d ^ 2)).filter
                (fun D'' => Odd D'' ∧ D''.Coprime (d ^ 2 * q0)),
                (μ d : ℝ) *
                  ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                  (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                    primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))) =
              ∑ D'' ∈ (Icc 1 (2 * N / d ^ 2)).filter
                (fun D'' => Odd D'' ∧ D''.Coprime q0),
                (μ d : ℝ) *
                  ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                  (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                    primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ)) := by
            apply sum_subset
            · intro D'' hD''
              have hm := mem_filter.mp hD''
              exact mem_filter.mpr ⟨hm.1, hm.2.1, (Nat.coprime_mul_iff_right.mp hm.2.2).2⟩
            · intro D'' hD'' hnD''
              have hm := mem_filter.mp hD''
              have hnot_d : ¬D''.Coprime (d ^ 2) := fun hdco =>
                hnD'' (mem_filter.mpr ⟨hm.1, hm.2.1, Nat.coprime_mul_iff_right.mpr ⟨hdco, hm.2.2⟩⟩)
              have hzero : (mulMoebius (shiftCoprime d α1) *
                  mulMoebius (shiftCoprime d β1)) D'' = 0 := by
                rw [ArithmeticFunction.mul_apply]
                apply sum_eq_zero; intro y hy
                have hym : y.1 * y.2 = D'' := (Nat.mem_divisorsAntidiagonal.mp hy).1
                by_cases h1 : d.Coprime y.1
                · by_cases h2 : d.Coprime y.2
                  · exfalso; apply hnot_d
                    rw [← hym]
                    exact (h1.mul_right h2).symm.pow_right 2
                  · change _ * ((if d.Coprime y.2 then β1 (d * y.2) else 0) * (μ y.2 : ℝ)) = 0
                    simp [h2]
                · change ((if d.Coprime y.1 then α1 (d * y.1) else 0) * (μ y.1 : ℝ)) * _ = 0
                  simp [h1]
              simp [hzero]
          have hpull : (∑ D'' ∈ (Icc 1 (2 * N / d ^ 2)).filter
                (fun D'' => Odd D'' ∧ D''.Coprime (d ^ 2 * q0)),
                (μ d : ℝ) *
                  (((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                    (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                      primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ)))) =
              ∑ D'' ∈ (Icc 1 (2 * N / d ^ 2)).filter
                (fun D'' => Odd D'' ∧ D''.Coprime q0),
                (μ d : ℝ) *
                  ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                  (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                    primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ)) := by
            rw [← hadd_co]; apply sum_congr rfl; intro _ _; ring
          rw [hpull]
          refine (sum_bij (fun D'' _ => d ^ 2 * D'') ?_ ?_ ?_ ?_).symm
          · intro D'' hD''
            have hm := mem_filter.mp hD''
            have hr := mem_Icc.mp hm.1
            have hle : d ^ 2 * D'' ≤ 2 * N := by
              have := (Nat.le_div_iff_mul_le (pow_pos hdp 2)).mp hr.2; rwa [mul_comm] at this
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hdp 2) hr.1, hle⟩,
              (hcd.1.pow).mul hm.2.1, (hcd.2.pow_left 2).mul_left hm.2.2, dvd_mul_right (d ^ 2) D''⟩
          · intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (pow_pos hdp 2) h
          · intro D' hD'
            have hm := mem_filter.mp hD'
            obtain ⟨D'', rfl⟩ := hm.2.2.2
            have hr := mem_Icc.mp hm.1
            have hD''le : D'' ≤ 2 * N / d ^ 2 :=
              (Nat.le_div_iff_mul_le (pow_pos hdp 2)).mpr (by rw [mul_comm]; exact hr.2)
            exact ⟨D'', mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hr.1, hD''le⟩,
              hm.2.1.of_dvd_nat (dvd_mul_left D'' (d ^ 2)),
              (Nat.coprime_mul_iff_left.mp hm.2.2.1).2⟩, rfl⟩
          · intro D'' _
            rw [Nat.mul_div_cancel_left D'' (pow_pos hdp 2)]
            have hm_eq : d ^ 2 * D'' * q0 = D'' * (d ^ 2 * q0) := by ring
            rw [hm_eq]
        · rw [if_neg hcd]
          apply sum_eq_zero; intro D' _
          by_cases hc : Odd D' ∧ D'.Coprime q0 ∧ d ^ 2 ∣ D'
          · exfalso; apply hcd
            have hd_D' : d ∣ D' := (dvd_pow_self d (by decide : 2 ≠ 0)).trans hc.2.2
            exact ⟨hc.1.of_dvd_nat hd_D', hc.2.1.coprime_dvd_left hd_D'⟩
          · simp [hc]
      rw [hswap]
      -- Split `d ∈ Icc 1 (2 * N)` at `E1`
      have hsplit_d := sum_filter_add_sum_filter_not (Icc 1 (2 * N)) (· ≤ E1)
        (fun d => if Odd d ∧ d.Coprime q0 then (μ d : ℝ) *
          ∑ D'' ∈ Icc 1 (2 * N),
            if Odd D'' ∧ D''.Coprime (d ^ 2 * q0) then
              ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                  primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))
            else 0 else 0)
      rw [← hsplit_d]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · -- Small `d ≤ E1`: apply `BilinearShiftedPrimeLevel`
        calc
          |∑ d ∈ (Icc 1 (2 * N)).filter (· ≤ E1),
              if Odd d ∧ d.Coprime q0 then (μ d : ℝ) *
                ∑ D'' ∈ Icc 1 (2 * N),
                  if Odd D'' ∧ D''.Coprime (d ^ 2 * q0) then
                    ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                      (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                        primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))
                  else 0 else 0|
              ≤ ∑ d ∈ (Icc 1 (2 * N)).filter (· ≤ E1),
                  C * (N : ℝ) / ((d : ℝ) ^ 2 * (q0 : ℝ) * log N ^ B) := by
                apply (abs_sum_le_sum_abs _ _).trans
                apply sum_le_sum; intro d hd
                have hdp : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
                have hdE1 : d ≤ E1 := (mem_filter.mp hd).2
                by_cases hcd : Odd d ∧ d.Coprime q0
                · rw [if_pos hcd, abs_mul]
                  apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound d)).trans
                  by_cases h1 : (e1 : ℝ) * (d : ℝ) ≤ 1
                  · by_cases h2 : (e2 : ℝ) * (d : ℝ) ≤ (2 * (N : ℝ)) ^ (θ - δ)
                    · have hQ1' : 1 ≤ (1 / (e1 : ℝ)) / (d : ℝ) := by
                        rw [div_div]
                        exact (one_le_div (by positivity)).mpr h1
                      have hQ2' : 1 ≤ ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ) := by
                        rw [div_div]
                        exact (one_le_div (by positivity)).mpr h2
                      have hprod_le : ((1 / (e1 : ℝ)) / (d : ℝ)) *
                          (((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ)) ≤
                          (2 * (N : ℝ)) ^ (θ - δ) := by
                        have h1e : (1 / (e1 : ℝ)) / (d : ℝ) ≤ 1 := by
                          rw [div_div]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.mul_pos he1p hdp) (by positivity)
                        have h2e : ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ) ≤
                            (2 * (N : ℝ)) ^ (θ - δ) := by
                          rw [div_div]; exact div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos he2p hdp)
                        exact (mul_le_mul h1e h2e (by positivity) (by positivity)).trans_eq (one_mul _)
                      have hq0'_bd : ((d ^ 2 * q0 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (δ / 2) := by
                        push_cast
                        apply le_trans _ hq0_bd
                        have hd2 : (d : ℝ) ^ 2 ≤ (E1 : ℝ) ^ 2 :=
                          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hdE1) 2
                        have hq0_eq : (q0 : ℝ) = (e : ℝ) ^ 2 * ((a * b : ℕ) : ℝ) := by
                          unfold q0; push_cast; ring
                        rw [hq0_eq, ← mul_assoc]
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hd2 (by positivity)) (by positivity)
                      have hres := hbdN ((1 / (e1 : ℝ)) / (d : ℝ))
                        (((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ))
                        (d ^ 2 * q0)
                        (mulMoebius (shiftCoprime d α1))
                        (mulMoebius (shiftCoprime d β1))
                        hQ1' hQ2' (Nat.mul_pos (pow_pos hdp 2) hq0_pos)
                        ((hcd.1.pow).mul hq0_odd) hq0'_bd hprod_le
                        (supported_shiftCoprime_mulMoebius hdp hα1s)
                        (supported_shiftCoprime_mulMoebius hdp hβ1s)
                        (oneBounded_shiftCoprime_mulMoebius hα1b)
                        (oneBounded_shiftCoprime_mulMoebius hβ1b)
                      simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hres
                    · have hzero : mulMoebius (shiftCoprime d β1) = 0 := by
                        ext r; by_cases hr0 : r = 0
                        · simp [hr0]
                        by_contra hne
                        have hb := supported_shiftCoprime_mulMoebius hdp hβ1s r hne
                        have hlt1 : ((2 * (N : ℝ)) ^ (θ - δ) / (e2 : ℝ)) / (d : ℝ) < 1 := by
                          rw [div_div]; exact (div_lt_one (by positivity)).mpr (lt_of_not_ge h2)
                        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
                        linarith
                      simp [hzero]; positivity
                  · have hzero : mulMoebius (shiftCoprime d α1) = 0 := by
                      ext r; by_cases hr0 : r = 0
                      · simp [hr0]
                      by_contra hne
                      have hb := supported_shiftCoprime_mulMoebius hdp hα1s r hne
                      have hlt1 : (1 / (e1 : ℝ)) / (d : ℝ) < 1 := by
                        rw [div_div]; exact (div_lt_one (by positivity)).mpr (lt_of_not_ge h1)
                      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
                      linarith
                    simp [hzero]; positivity
                · rw [if_neg hcd, abs_zero]; positivity
          _ = (C * (N : ℝ) / ((q0 : ℝ) * log N ^ B)) *
                ∑ d ∈ (Icc 1 (2 * N)).filter (· ≤ E1), (1 : ℝ) / (d : ℝ) ^ 2 := by
                rw [mul_sum]; apply sum_congr rfl; intro d _; ring
          _ ≤ 2 * C * (N : ℝ) / ((q0 : ℝ) * log N ^ B) := by
                have hsum_sq : (∑ d ∈ (Icc 1 (2 * N)).filter (· ≤ E1), (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
                  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                    (fun _ _ _ => by positivity)).trans
                  have hset : Icc 1 (2 * N) = insert 1 (Icc 2 (2 * N)) := by
                    ext d; simp only [mem_Icc, mem_insert]; omega
                  rw [hset, sum_insert (by simp)]
                  have ht := inv_sq_tail_le (E0 := 1) (M := 2 * N) le_rfl
                  norm_num at ht ⊢; linarith
                calc
                  (C * (N : ℝ) / ((q0 : ℝ) * log N ^ B)) *
                      ∑ d ∈ (Icc 1 (2 * N)).filter (· ≤ E1), (1 : ℝ) / (d : ℝ) ^ 2
                      ≤ (C * (N : ℝ) / ((q0 : ℝ) * log N ^ B)) * 2 :=
                        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
                  _ = 2 * C * (N : ℝ) / ((q0 : ℝ) * log N ^ B) := by ring
      · -- Large `d > E1`: unconditional `1 / d^2` tail via `tau_pow_inv_sq_tail_of_rpow`
        have hnot_eq : (Icc 1 (2 * N)).filter (fun d => ¬d ≤ E1) = Icc (E1 + 1) (2 * N) := by
          ext d; simp only [mem_filter, mem_Icc, not_le]; omega
        rw [hnot_eq]
        calc
          |∑ d ∈ Icc (E1 + 1) (2 * N),
              if Odd d ∧ d.Coprime q0 then (μ d : ℝ) *
                ∑ D'' ∈ Icc 1 (2 * N),
                  if Odd D'' ∧ D''.Coprime (d ^ 2 * q0) then
                    ((mulMoebius (shiftCoprime d α1) * mulMoebius (shiftCoprime d β1)) D'') *
                      (((hits N (D'' * (d ^ 2 * q0))).card : ℝ) -
                        primeMass N / ((D'' * (d ^ 2 * q0)).totient : ℝ))
                  else 0 else 0|
              ≤ ∑ d ∈ Icc (E1 + 1) (2 * N),
                  6 * (N : ℝ) * (wt (e ^ 2) * wt a * wt b) *
                    (tau d ^ 2 / (d : ℝ) ^ 2) *
                    (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
                apply (abs_sum_le_sum_abs _ _).trans
                apply sum_le_sum; intro d hd
                have hdp : 1 ≤ d := by have := (mem_Icc.mp hd).1; omega
                by_cases hcd : Odd d ∧ d.Coprime q0
                · rw [if_pos hcd, abs_mul]
                  apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound d)).trans
                  apply (abs_sum_le_sum_abs _ _).trans
                  rw [mul_sum]
                  apply sum_le_sum; intro D'' hD''
                  have hD''p : 1 ≤ D'' := (mem_Icc.mp hD'').1
                  by_cases hD''c : Odd D'' ∧ D''.Coprime (d ^ 2 * q0)
                  · rw [if_pos hD''c, abs_mul]
                    have hcoeff : |(mulMoebius (shiftCoprime d α1) *
                        mulMoebius (shiftCoprime d β1)) D''| ≤ tau D'' :=
                      oneBounded_mul_abs_le_tau
                        (oneBounded_shiftCoprime_mulMoebius hα1b)
                        (oneBounded_shiftCoprime_mulMoebius hβ1b) D''
                    set m := D'' * (d ^ 2 * q0)
                    have hmp : 0 < m := Nat.mul_pos hD''p (Nat.mul_pos (pow_pos hdp 2) hq0_pos)
                    have hdiff : |((hits N m).card : ℝ) - primeMass N / (m.totient : ℝ)| ≤
                        6 * (N : ℝ) * wt m := by
                      apply (abs_sub _ _).trans
                      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_div,
                        abs_of_nonneg (show 0 ≤ (m.totient : ℝ) from Nat.cast_nonneg _)]
                      have h1 : ((hits N m).card : ℝ) ≤ 2 * (N : ℝ) * wt m :=
                        (hits_le N m hmp).trans (by
                          rw [div_eq_mul_one_div]
                          apply mul_le_mul_of_nonneg_left _ (by positivity)
                          unfold wt
                          exact div_le_div_of_nonneg_right (one_tau hmp) (Nat.cast_nonneg _))
                      have h2 : |primeMass N| / (m.totient : ℝ) ≤ 4 * (N : ℝ) * wt m := by
                        rw [div_eq_mul_one_div]
                        exact mul_le_mul (primeMass_le hN1) (totient_bound hmp)
                          (by positivity) (by positivity)
                      linarith
                    have hwt_m : wt m ≤ wt D'' * (wt (d ^ 2) * (wt (e ^ 2) * wt a * wt b)) := by
                      unfold m q0
                      apply (wt_mul D'' (d ^ 2 * (e ^ 2 * (a * b)))).trans
                      apply mul_le_mul_of_nonneg_left _ (wt_nonneg D'')
                      apply (wt_mul (d ^ 2) (e ^ 2 * (a * b))).trans
                      apply mul_le_mul_of_nonneg_left _ (wt_nonneg (d ^ 2))
                      apply (wt_mul (e ^ 2) (a * b)).trans
                      rw [mul_assoc]
                      exact mul_le_mul_of_nonneg_left (wt_mul a b) (wt_nonneg (e ^ 2))
                    have hwt_d2 : wt (d ^ 2) ≤ tau d ^ 2 / (d : ℝ) ^ 2 := by
                      unfold wt
                      rw [pow_two d, Nat.cast_mul, ← pow_two (d : ℝ), pow_two (tau d)]
                      exact div_le_div_of_nonneg_right (tau_mul_le d d) (by positivity)
                    have hwt_prod : wt m ≤ wt D'' * (tau d ^ 2 / (d : ℝ) ^ 2) *
                        (wt (e ^ 2) * wt a * wt b) :=
                      hwt_m.trans (by
                        have h1 := wt_nonneg D''; have h2 := wt_nonneg (e ^ 2)
                        have h3 := wt_nonneg a; have h4 := wt_nonneg b
                        have h5 : 0 ≤ wt (e ^ 2) * wt a * wt b := mul_nonneg (mul_nonneg h2 h3) h4
                        calc
                          wt D'' * (wt (d ^ 2) * (wt (e ^ 2) * wt a * wt b))
                              ≤ wt D'' * ((tau d ^ 2 / (d : ℝ) ^ 2) * (wt (e ^ 2) * wt a * wt b)) :=
                                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwt_d2 h5) h1
                          _ = wt D'' * (tau d ^ 2 / (d : ℝ) ^ 2) * (wt (e ^ 2) * wt a * wt b) := by
                                ring)
                    calc
                      |(mulMoebius (shiftCoprime d α1) *
                          mulMoebius (shiftCoprime d β1)) D''| *
                          |((hits N m).card : ℝ) - primeMass N / (m.totient : ℝ)|
                          ≤ tau D'' * (6 * (N : ℝ) * wt m) :=
                            mul_le_mul hcoeff hdiff (abs_nonneg _) (by unfold tau; positivity)
                      _ ≤ tau D'' * (6 * (N : ℝ) * (wt D'' * (tau d ^ 2 / (d : ℝ) ^ 2) *
                            (wt (e ^ 2) * wt a * wt b))) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_left hwt_prod (by positivity))
                              (by unfold tau; positivity)
                      _ = 6 * (N : ℝ) * (wt (e ^ 2) * wt a * wt b) *
                            (tau d ^ 2 / (d : ℝ) ^ 2) * (tau D'' ^ 2 / (D'' : ℝ)) := by
                            unfold wt tau; rw [pow_two]; ring
                  · rw [if_neg hD''c, abs_zero]
                    have hDnn : 0 ≤ wt (e ^ 2) * wt a * wt b :=
                      mul_nonneg (mul_nonneg (wt_nonneg _) (wt_nonneg _)) (wt_nonneg _)
                    exact mul_nonneg
                      (mul_nonneg (mul_nonneg (by positivity) hDnn) (by positivity))
                      (by positivity)
                · rw [if_neg hcd, abs_zero]
                  have h1 : 0 ≤ ∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ) :=
                    sum_nonneg fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _)
                  have hDnn : 0 ≤ wt (e ^ 2) * wt a * wt b :=
                    mul_nonneg (mul_nonneg (wt_nonneg _) (wt_nonneg _)) (wt_nonneg _)
                  exact mul_nonneg
                    (mul_nonneg (mul_nonneg (by positivity) hDnn)
                      (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (pow_nonneg (Nat.cast_nonneg _) 2)))
                    h1
          _ = 6 * (N : ℝ) * (wt (e ^ 2) * wt a * wt b) *
                (∑ d ∈ Icc (E1 + 1) (2 * N), tau d ^ 2 / (d : ℝ) ^ 2) *
                (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
                rw [← sum_mul, ← mul_sum]
          _ ≤ 12 * (N : ℝ) / Real.sqrt E1 * (wt (e ^ 2) * wt a * wt b) *
                (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
                have ht := tau_pow_inv_sq_tail_of_rpow hE1 htau_d
                have h1 : 0 ≤ ∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ) :=
                  sum_nonneg fun _ _ => by unfold tau; positivity
                have := wt_nonneg (e ^ 2); have := wt_nonneg a; have := wt_nonneg b
                apply mul_le_mul_of_nonneg_right _ h1
                calc
                  6 * (N : ℝ) * (wt (e ^ 2) * wt a * wt b) *
                      (∑ d ∈ Icc (E1 + 1) (2 * N), tau d ^ 2 / (d : ℝ) ^ 2)
                      ≤ 6 * (N : ℝ) * (wt (e ^ 2) * wt a * wt b) * (2 / Real.sqrt E1) :=
                        mul_le_mul_of_nonneg_left ht (by positivity)
                  _ = 12 * (N : ℝ) / Real.sqrt E1 * (wt (e ^ 2) * wt a * wt b) := by ring
    -- Step 3: sum over `e1 ∈ e.divisors` (`tau e` slices)
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      ∑ e1 ∈ e.divisors, |∑ D' ∈ Icc 1 (2 * N),
          if Odd D' ∧ Squarefree D' ∧ D'.Coprime q0 then
            ((mulMoebius (sliceFactor e1 (e / e1) α) *
              mulMoebius (sliceFactor (e / e1) e1 β)) D') *
              (((hits N (D' * q0)).card : ℝ) - primeMass N / ((D' * q0).totient : ℝ))
          else 0|
          ≤ ∑ _e1 ∈ e.divisors,
              (2 * C * (N : ℝ) / ((q0 : ℝ) * log N ^ B) +
               12 * (N : ℝ) / Real.sqrt E1 * (wt (e ^ 2) * wt a * wt b) *
                 (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ))) :=
            sum_le_sum hslice_bd
      _ = 2 * C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ B) +
          12 * (N : ℝ) / Real.sqrt E1 * (tau e * wt (e ^ 2) * wt a * wt b) *
            (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
            unfold tau q0; push_cast; ring
  · have hzero : shiftedWFErrorTermOdd N e a b lam = 0 := by
      unfold shiftedWFErrorTermOdd
      apply sum_eq_zero; intro D _
      by_cases hc : Odd D ∧ e ∣ D ∧ D.Coprime (a * b)
      · have hnsqD : ¬Squarefree D := fun hs => hsqe (hs.squarefree_of_dvd hc.2.1)
        simp [hc, moebius_eq_zero_of_not_squarefree hnsqD]
      · simp [hc]
    rw [hzero, abs_zero]
    have h1 : 0 ≤ ∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ) :=
      sum_nonneg fun _ _ => by unfold tau; positivity
    have := wt_nonneg (e ^ 2); have := wt_nonneg a; have := wt_nonneg b
    unfold tau; positivity

/-- Elementary bound: `∑_{e ∈ Icc 1 E0} τ(e) / e^2 ≤ 6` for every `E0 : ℕ`. -/
theorem sum_tau_inv_sq_le_six (E0 : ℕ) :
    (∑ e ∈ Icc 1 E0, tau e / (e : ℝ) ^ 2) ≤ 6 := by
  by_cases hE0 : E0 = 0
  · simp [hE0]
  have hset : Icc 1 E0 = insert 1 (Icc 2 E0) := by
    ext e; simp only [mem_Icc, mem_insert]; omega
  rw [hset, sum_insert (by simp)]
  have h1 : tau 1 / ((1 : ℕ) : ℝ) ^ 2 = 1 := by unfold tau; norm_num
  rw [h1]
  have htail : (∑ e ∈ Icc 2 E0, tau e / (e : ℝ) ^ 2) ≤ 4 := by
    calc
      ∑ e ∈ Icc 2 E0, tau e / (e : ℝ) ^ 2
          ≤ ∑ e ∈ Icc 2 E0, 2 * ((1 : ℝ) / (e : ℝ) ^ ((3 : ℝ) / 2)) := by
            apply sum_le_sum; intro e he
            have hep : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by have := (mem_Icc.mp he).1; omega)
            have ht : tau e ≤ 2 * Real.sqrt e :=
              tau_le_two_sqrt (show 1 ≤ e by have := (mem_Icc.mp he).1; omega)
            calc
              tau e / (e : ℝ) ^ 2
                  ≤ 2 * Real.sqrt e / (e : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right ht (by positivity)
              _ = 2 * ((1 : ℝ) / (e : ℝ) ^ ((3 : ℝ) / 2)) := by
                    rw [Real.sqrt_eq_rpow, mul_div_assoc, ← rpow_natCast (e : ℝ) 2,
                      ← rpow_sub hep, show (1 : ℝ) / 2 - (2 : ℕ) = -((3 : ℝ) / 2) by norm_num,
                      rpow_neg hep.le, one_div]
      _ = 2 * ∑ e ∈ Icc 2 E0, (1 : ℝ) / (e : ℝ) ^ ((3 : ℝ) / 2) := (mul_sum _ _ _).symm
      _ ≤ 2 * (2 / Real.sqrt ((1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_rpow_three_halves_tail_le (E0 := 1) (M := E0) le_rfl) (by norm_num)
      _ = 4 := by norm_num
  linarith

/-- Unconditional reduction of `TypeI_high` directly to `BilinearShiftedPrimeLevel (4 / 7)`
with NO `ShiftedPrimeWFLevel` and NO `HighMainTermNegligible` hypotheses! -/
theorem typeI_high_negligible_of_bilinear_4_7 {s : Predicates} {K : ℕ}
    {w : ℕ → ℕ → ℝ} {δ : ℝ}
    (hδ : 1 / 2500 < δ) (hδ_lt : δ < 4 / 7)
    (hsup : shortSupport w)
    (hctrl : controlled w K)
    (hwf_high : ∀ᶠ N : ℕ in atTop,
      Scheme9.WellFactorable ((2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ)) (toArith (high w N)))
    (hbil : BilinearShiftedPrimeLevel (4 / 7)) :
    negligible (term (actualCut s) (high w) typeI) := by
  intro B c hc
  let B' : ℕ := 2 * (B + 2 ^ (K + 1) + 4)
  let B'' : ℕ := 2 * (B + 18)
  have hB'_ge : 2 * (B + 2 ^ (K + 1) + 4) ≤ B' := le_rfl
  obtain ⟨C, hC, hbil_bd⟩ := bilinear_implies_shiftedWFErrorTermOdd_bound
    (show (4 : ℝ) / 7 ≤ 1 by norm_num) hbil (B + 3) δ (by linarith)
  have hlog_top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc3 : 0 < c / 3 := by positivity
  -- Show `(log N)^{2 B'' + 2 B'} * (2N)^{2/10000} ≤ (2N)^{δ/2}` eventually since `δ/2 > 2/10000`
  have hsmall_q0 : ∀ᶠ N : ℕ in atTop,
      (⌊log N ^ B''⌋₊ : ℝ) ^ 2 * (⌊log N ^ B'⌋₊ : ℝ) ^ 2 *
        (((cutU N * cutU N : ℕ) : ℝ)) ≤ (2 * (N : ℝ)) ^ (δ / 2) := by
    have hgap : (0 : ℝ) < δ / 2 - 2 / 10000 := by linarith
    have hlog_pow := (isLittleO_log_rpow_rpow_atTop ((2 * B'' + 2 * B' : ℕ) : ℝ) hgap).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog_pow] with N hN hlp
    change ‖log N ^ ((2 * B'' + 2 * B' : ℕ) : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (δ / 2 - 2 / 10000)‖ at hlp
    have hln : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlp' : log N ^ (2 * B'' + 2 * B') ≤ (N : ℝ) ^ (δ / 2 - 2 / 10000) := by
      simpa only [Real.norm_eq_abs, one_mul, rpow_natCast,
        abs_of_nonneg (pow_nonneg hln _),
        abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) _)] using hlp
    have hN2 : (N : ℝ) ^ (δ / 2 - 2 / 10000) ≤ (2 * (N : ℝ)) ^ (δ / 2 - 2 / 10000) :=
      rpow_le_rpow (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) N]) hgap.le
    have hE0 : (⌊log N ^ B'⌋₊ : ℝ) ^ 2 ≤ log N ^ (2 * B') := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg ⌊log N ^ B'⌋₊)
        (Nat.floor_le (pow_nonneg hln B')) 2
      exact h.trans_eq (by rw [← pow_mul, mul_comm])
    have hE1 : (⌊log N ^ B''⌋₊ : ℝ) ^ 2 ≤ log N ^ (2 * B'') := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg ⌊log N ^ B''⌋₊)
        (Nat.floor_le (pow_nonneg hln B'')) 2
      exact h.trans_eq (by rw [← pow_mul, mul_comm])
    have hU : (cutU N : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) :=
      Nat.floor_le (by positivity)
    calc
      (⌊log N ^ B''⌋₊ : ℝ) ^ 2 * (⌊log N ^ B'⌋₊ : ℝ) ^ 2 * (((cutU N * cutU N : ℕ) : ℝ))
          ≤ log N ^ (2 * B'' + 2 * B') *
              ((2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000)) := by
            rw [Nat.cast_mul, pow_add]
            have hp1 : log N ^ (2 * B'') * log N ^ (2 * B') ≥ (⌊log N ^ B''⌋₊ : ℝ) ^ 2 * (⌊log N ^ B'⌋₊ : ℝ) ^ 2 :=
              mul_le_mul hE1 hE0 (pow_nonneg (Nat.cast_nonneg _) 2) (pow_nonneg hln _)
            have hp2 : (cutU N : ℝ) * (cutU N : ℝ) ≤
                (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) :=
              mul_le_mul hU hU (Nat.cast_nonneg _) (rpow_nonneg (by positivity) _)
            exact mul_le_mul hp1 hp2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (pow_nonneg hln _) (pow_nonneg hln _))
      _ ≤ (2 * (N : ℝ)) ^ (δ / 2 - 2 / 10000) *
            ((2 * (N : ℝ)) ^ ((1 : ℝ) / 10000) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_right (hlp'.trans hN2) (mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg (by positivity) _))
      _ = (2 * (N : ℝ)) ^ (δ / 2) := by
            rw [← rpow_add (by positivity), ← rpow_add (by positivity)]
            congr 1; ring
  have hE1_top : Tendsto (fun N : ℕ => ⌊log N ^ B''⌋₊) atTop atTop := by
    have hp : 0 < B'' := by omega
    have hpt := (tendsto_pow_atTop hp.ne').comp hlog_top
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hpt.eventually_ge_atTop (M : ℝ))
    exact ⟨N0, fun N hN => Nat.le_floor (hN0 N hN)⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (Erdos287.Scheme15Pool.divisor_bound
    (show (0 : ℝ) < 1 / 6 by norm_num))
  have hE0_le_2N : ∀ᶠ N : ℕ in atTop, ⌊log N ^ B'⌋₊ ≤ 2 * N := by
    have hlp := (isLittleO_log_rpow_rpow_atTop (B' : ℝ)
      (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlp] with N hN h
    change ‖log N ^ (B' : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (1 : ℝ)‖ at h
    have hln : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have h' : log N ^ B' ≤ (N : ℝ) := by
      simpa only [Real.norm_eq_abs, one_mul, rpow_natCast, rpow_one,
        abs_of_nonneg (pow_nonneg hln B'),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
    exact Nat.floor_le_of_le (h'.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]))
  let C_tot : ℝ := 48 * C + 12 * (4 : ℝ) ^ 16
  filter_upwards [typeI_high_eq_convPart_eventually s hsup,
    convTailE_bound_log_cut s hctrl hB'_ge hc3,
    highMainTerm_odd_negligible_of_controlled s B' hsup hctrl B (c / 3) hc3,
    hwf_high, hbil_bd, hsmall_q0, hE0_le_2N,
    eventually_ge_atTop 2,
    hE1_top.eventually_ge_atTop (max 1 n0),
    hlog_top.eventually_ge_atTop (max 4 (3 * C_tot / c))]
    with N heq htail_bd hmain_bd hwfN hbdN hq0N hE0_N hN hE1_ge hlog_ge
  change max 4 (3 * C_tot / c) ≤ log N at hlog_ge
  have hl4 : 4 ≤ log N := le_trans (le_max_left _ _) hlog_ge
  have hlc : 3 * C_tot / c ≤ log N := le_trans (le_max_right _ _) hlog_ge
  have hlp : 0 < log N := by linarith
  have hN1 : 1 ≤ N := by omega
  set E0 := ⌊log N ^ B'⌋₊
  set E1 := ⌊log N ^ B''⌋₊
  set U := (actualCut s N).U
  have hE1_1 : 1 ≤ E1 := le_trans (le_max_left _ _) hE1_ge
  have hE1_n0 : n0 ≤ E1 := le_trans (le_max_right _ _) hE1_ge
  have htau_d : ∀ d ∈ Icc (E1 + 1) (2 * N), tau d ^ 2 ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by
    intro d hd
    have hde : n0 ≤ d := hE1_n0.trans (by have := (mem_Icc.mp hd).1; omega)
    have hf := hn0 d hde d le_rfl
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by have := (mem_Icc.mp hd).1; omega)
    calc
      tau d ^ 2 ≤ ((d : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
      _ = (d : ℝ) ^ ((1 : ℝ) / 3) := by rw [← rpow_mul_natCast (by linarith)]; norm_num
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have herr_bd : |(- ∑ e ∈ Icc 1 E0, if Odd e then (μ e : ℝ) *
      ∑ a ∈ Icc 1 U, (μ a : ℝ) *
        ∑ b ∈ Icc 1 U, (μ b : ℝ) *
          if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b (high w N) else 0 else 0)| ≤
      C_tot * (N : ℝ) / log N ^ (B + 1) := by
    rw [abs_neg]
    have hQ1 : 1 ≤ (2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ) :=
      one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) (by linarith)
    have hE1_half : log N ^ B'' / 2 ≤ (E1 : ℝ) := by
      have hfl : log N ^ B'' - 1 ≤ (E1 : ℝ) := by linarith [Nat.lt_floor_add_one (log N ^ B'')]
      have h2 : (2 : ℝ) ≤ log N ^ B'' := by
        calc
          (2 : ℝ) ≤ log N := by linarith
          _ = log N ^ 1 := (pow_one _).symm
          _ ≤ log N ^ B'' := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hsqrt_E1 : log N ^ (B + 17) ≤ Real.sqrt E1 := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hsq : (log N ^ (B + 17)) ^ 2 = log N ^ (2 * (B + 17)) := by rw [← pow_mul]; ring_nf
      rw [hsq]
      have hgap : 2 * log N ^ (2 * (B + 17)) ≤ log N ^ B'' := by
        calc
          2 * log N ^ (2 * (B + 17))
              ≤ log N ^ 2 * log N ^ (2 * (B + 17)) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = log N ^ B'' := by rw [← pow_add]; congr 1; omega
      linarith
    have hlog_inv : 12 * (N : ℝ) / Real.sqrt E1 ≤ 12 * (N : ℝ) / log N ^ (B + 17) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_E1
    calc
      |∑ e ∈ Icc 1 E0, if Odd e then (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b (high w N) else 0 else 0|
          ≤ ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
              (2 * C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ (B + 3)) +
               12 * (N : ℝ) / Real.sqrt E1 * (tau e * wt (e ^ 2) * wt a * wt b) *
                 (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ))) := by
            apply (abs_sum_le_sum_abs _ _).trans
            apply sum_le_sum; intro e he
            by_cases hoe : Odd e
            · rw [if_pos hoe, abs_mul]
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
                have hle_q0 : (E1 : ℝ) ^ 2 * (e : ℝ) ^ 2 * ((a * b : ℕ) : ℝ) ≤
                    (2 * (N : ℝ)) ^ (δ / 2) := by
                  apply le_trans _ hq0N
                  apply mul_le_mul _ (by exact_mod_cast Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2)
                    (Nat.cast_nonneg _) (by positivity)
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp he).2) 2)
                    (by positivity)
                exact hbdN (high w N) e a b E1 (mem_Icc.mp he).1 (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
                  hE1_1 hoe hco hle_q0 htau_d hQ1 hwfN
              · rw [if_neg hco, abs_zero]
                have h1 : 0 ≤ ∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ) :=
                  sum_nonneg fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _)
                have h2 : 0 ≤ tau e * wt (e ^ 2) * wt a * wt b :=
                  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _)) (wt_nonneg _)) (wt_nonneg _)
                have h3 : 0 ≤ 2 * C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ (B + 3)) :=
                  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pow_nonneg hlp.le _))
                exact add_nonneg h3 (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) h2) h1)
            · rw [if_neg hoe, abs_zero]
              apply sum_nonneg; intro a _; apply sum_nonneg; intro b _
              have h1 : 0 ≤ ∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ) :=
                sum_nonneg fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _)
              have h2 : 0 ≤ tau e * wt (e ^ 2) * wt a * wt b :=
                mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _)) (wt_nonneg _)) (wt_nonneg _)
              have h3 : 0 ≤ 2 * C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ (B + 3)) :=
                div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                  (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pow_nonneg hlp.le _))
              exact add_nonneg h3 (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) h2) h1)
      _ = (2 * C * (N : ℝ) / log N ^ (B + 3)) *
            (∑ e ∈ Icc 1 E0, tau e / (e : ℝ) ^ 2) *
            (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 +
          (12 * (N : ℝ) / Real.sqrt E1) *
            (∑ e ∈ Icc 1 E0, tau e * wt (e ^ 2)) *
            (∑ a ∈ Icc 1 U, wt a) ^ 2 *
            (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
            simp_rw [sum_add_distrib]
            congr 1
            · rw [pow_two, sum_mul_sum]
              calc
                ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
                    2 * C * tau e * (N : ℝ) / ((e : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) * log N ^ (B + 3))
                    = ∑ e ∈ Icc 1 E0, (2 * C * (N : ℝ) / log N ^ (B + 3)) * (tau e / (e : ℝ) ^ 2) *
                        (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, (1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (b : ℝ))) := by
                      apply sum_congr rfl; intro e _
                      rw [mul_sum]; apply sum_congr rfl; intro a _
                      rw [mul_sum]; apply sum_congr rfl; intro b _; ring
                _ = _ := by rw [← sum_mul, ← mul_sum]
            · rw [pow_two, sum_mul_sum]
              calc
                ∑ e ∈ Icc 1 E0, ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
                    12 * (N : ℝ) / Real.sqrt E1 * (tau e * wt (e ^ 2) * wt a * wt b) *
                      (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ))
                    = ∑ e ∈ Icc 1 E0, (12 * (N : ℝ) / Real.sqrt E1) * (tau e * wt (e ^ 2)) *
                        (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, wt a * wt b) *
                        (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) := by
                      apply sum_congr rfl; intro e _
                      simp_rw [← sum_mul]; congr 1
                      rw [mul_sum]; apply sum_congr rfl; intro a _
                      rw [mul_sum]; apply sum_congr rfl; intro b _; ring
                _ = _ := by rw [← sum_mul, ← sum_mul, ← mul_sum]
      _ ≤ 48 * C * (N : ℝ) / log N ^ (B + 1) +
          12 * (4 : ℝ) ^ 16 * (N : ℝ) / log N ^ (B + 1) := by
            apply add_le_add
            · have he_s := sum_tau_inv_sq_le_six E0
              have ha_s : (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 ≤ 4 * log N ^ 2 := by
                by_cases hU0 : U = 0
                · simp [hU0]; positivity
                have hU1 : 1 ≤ U := Nat.pos_of_ne_zero hU0
                have h1 := harmonic_sum_le_one_add_log hU1
                have hlogU : log (U : ℝ) ≤ log N + 1 := by
                  have := log_le_log (show (0 : ℝ) < (U : ℝ) by exact_mod_cast hU1)
                    (show (U : ℝ) ≤ ((2 * N : ℕ) : ℝ) by exact_mod_cast cutU_le_two_mul hN1)
                  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at this
                  linarith [Real.log_two_lt_d9]
                calc
                  (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2
                      ≤ (2 * log N) ^ 2 :=
                        pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (by linarith) 2
                  _ = 4 * log N ^ 2 := by ring
              calc
                (2 * C * (N : ℝ) / log N ^ (B + 3)) *
                    (∑ e ∈ Icc 1 E0, tau e / (e : ℝ) ^ 2) *
                    (∑ a ∈ Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2
                    ≤ (2 * C * (N : ℝ) / log N ^ (B + 3)) * 6 * (4 * log N ^ 2) := by
                      apply mul_le_mul _ ha_s (by positivity) (by positivity)
                      exact mul_le_mul_of_nonneg_left he_s (by positivity)
                _ = 48 * C * (N : ℝ) / log N ^ (B + 1) := by
                      rw [show B + 3 = (B + 1) + 2 by omega, pow_add]; field_simp; ring
            · have he_s : (∑ e ∈ Icc 1 E0, tau e * wt (e ^ 2)) ≤ (4 * log N) ^ 8 := by
                calc
                  ∑ e ∈ Icc 1 E0, tau e * wt (e ^ 2)
                      ≤ ∑ e ∈ Icc 1 (2 * N), tau e ^ 2 * wt e := by
                        apply (sum_le_sum fun e he => by
                          have hep : 1 ≤ e := (mem_Icc.mp he).1
                          have htn : 0 ≤ tau e := Nat.cast_nonneg _
                          have hwn : 0 ≤ wt e := wt_nonneg e
                          have hw : wt (e ^ 2) ≤ tau e * wt e := by
                            rw [pow_two]
                            apply (wt_mul e e).trans
                            exact mul_le_mul_of_nonneg_right
                              (div_le_self htn (by exact_mod_cast hep)) hwn
                          calc
                            tau e * wt (e ^ 2) ≤ tau e * (tau e * wt e) :=
                              mul_le_mul_of_nonneg_left hw htn
                            _ = tau e ^ 2 * wt e := by rw [pow_two]; ring).trans
                        exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hE0_N)
                          (fun _ _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (wt_nonneg _))
                  _ ≤ (4 * log N) ^ 8 := by
                        simpa [show 2 ^ (2 + 1) = 8 by decide] using
                          sum_tau_pow_wt_le 2 hN1 (by linarith)
              have ha_s : (∑ a ∈ Icc 1 U, wt a) ^ 2 ≤ (4 * log N) ^ 4 := by
                have h1 := sum_wt_le_four_log_sq hN1 (by linarith) (cutU_le_two_mul hN1)
                exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => wt_nonneg _) h1 2).trans_eq
                  (by rw [← pow_mul])
              have hD_s : (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) ≤ (4 * log N) ^ 4 := by
                have hrew : (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ)) =
                    ∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 1 * wt D'' := by
                  apply sum_congr rfl; intro _ _; unfold wt tau; rw [pow_one, pow_two]; ring
                rw [hrew]
                simpa [show 2 ^ (1 + 1) = 4 by decide] using
                  sum_tau_pow_wt_le 1 hN1 (by linarith)
              calc
                (12 * (N : ℝ) / Real.sqrt E1) *
                    (∑ e ∈ Icc 1 E0, tau e * wt (e ^ 2)) *
                    (∑ a ∈ Icc 1 U, wt a) ^ 2 *
                    (∑ D'' ∈ Icc 1 (2 * N), tau D'' ^ 2 / (D'' : ℝ))
                    ≤ (12 * (N : ℝ) / log N ^ (B + 17)) *
                        (4 * log N) ^ 8 * (4 * log N) ^ 4 * (4 * log N) ^ 4 := by
                      apply mul_le_mul _ hD_s (sum_nonneg fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _)) (by positivity)
                      apply mul_le_mul _ ha_s (pow_nonneg (sum_nonneg fun _ _ => wt_nonneg _) 2) (by positivity)
                      exact mul_le_mul hlog_inv he_s (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _)) (by positivity)
                _ = 12 * (4 : ℝ) ^ 16 * (N : ℝ) / log N ^ (B + 1) := by
                      rw [mul_pow]
                      have h4 : (4 : ℝ) ^ 16 = (4 : ℝ) ^ 8 * (4 : ℝ) ^ 4 * (4 : ℝ) ^ 4 := by
                        rw [← pow_add, ← pow_add]
                      have hp1 : log N ^ (B + 17) =
                          log N ^ (B + 1) * log N ^ 8 * log N ^ 4 * log N ^ 4 := by
                        rw [← pow_add, ← pow_add, ← pow_add]
                      rw [h4, hp1]; field_simp
      _ = C_tot * (N : ℝ) / log N ^ (B + 1) := by unfold C_tot; ring
  have herr_mul : |(- ∑ e ∈ Icc 1 E0, if Odd e then (μ e : ℝ) *
      ∑ a ∈ Icc 1 U, (μ a : ℝ) *
        ∑ b ∈ Icc 1 U, (μ b : ℝ) *
          if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b (high w N) else 0 else 0)| *
      log N ^ B ≤ c / 3 * (N : ℝ) := by
    apply (mul_le_mul_of_nonneg_right herr_bd (pow_nonneg hlp.le B)).trans
    rw [pow_succ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hk := (div_le_iff₀ hc).mp hlc
    have hk2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ (N : ℝ) * log N ^ B by positivity)
    nlinarith
  have hterm_eq : term (actualCut s) (high w) convTypeI N =
      term (actualCut s) (fun _ => high w N) convTypeI N := rfl
  rw [heq, hterm_eq, convTypeI_eq_mainE_add_tailE s (high w N) N E0,
      convMainE_eq_main_odd_add_err_odd U E0 N (high w N)]
  have hmain_bd' : |(- ∑ D ∈ Icc 1 (2 * N), if Odd D then high w N D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0)| * log N ^ B ≤
      c / 3 * (N : ℝ) := hmain_bd
  have htri : |((- ∑ D ∈ Icc 1 (2 * N), if Odd D then high w N D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0) +
      (- ∑ e ∈ Icc 1 E0, if Odd e then (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b (high w N) else 0 else 0)) +
      convTailE U E0 N (high w N)| ≤
      |(- ∑ D ∈ Icc 1 (2 * N), if Odd D then high w N D * (μ D : ℝ) *
        ∑ e ∈ D.divisors with e ≤ E0, (μ e : ℝ) *
          ∑ a ∈ cols U D, (μ a : ℝ) *
            ∑ b ∈ cols U D, (μ b : ℝ) *
              (primeMass N / ((D * e * (a * b)).totient : ℝ)) else 0)| +
      |(- ∑ e ∈ Icc 1 E0, if Odd e then (μ e : ℝ) *
          ∑ a ∈ Icc 1 U, (μ a : ℝ) *
            ∑ b ∈ Icc 1 U, (μ b : ℝ) *
              if (a * b).Coprime (2 * e) then shiftedWFErrorTermOdd N e a b (high w N) else 0 else 0)| +
      |convTailE U E0 N (high w N)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hlp.le B)
  linarith

/-- End-to-end conditional finiteness directly from `BilinearShiftedPrimeLevel (4 / 7)`
(NO `ShiftedPrimeWFLevel` and NO `HighMainTermNegligible` hypotheses!). -/
theorem wf_bridge_prime_finiteness_bilinear {s : Predicates} {K : ℕ}
    {w : ℕ → ℕ → ℝ} {δ : ℝ}
    (hδ : 1 / 2500 < δ) (hδ_lt : δ < 4 / 7)
    (b : moderate K w) (ma : pointwiseMajor w) (sup : shortSupport w)
    (hctrl : controlled w K)
    (hwf_high : ∀ᶠ N : ℕ in atTop,
      Scheme9.WellFactorable ((2 * (N : ℝ)) ^ ((4 : ℝ) / 7 - δ)) (toArith (high w N)))
    (hbil : BilinearShiftedPrimeLevel (4 / 7))
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  smoothed_suboctave_finiteness
    (excision_from_high b ma
      (typeI_high_negligible_of_bilinear_4_7 hδ hδ_lt sup hctrl hwf_high hbil) sh) g

/-! ## Section 3: Full `η`-parameterization (`uniform_mixed_main_eta` → `actual_low_typeI_eta`) -/

/-- `uniform_mixed_main` generalized to arbitrary `η ∈ (0, 1)`. -/
theorem uniform_mixed_main_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D t : ℕ, 1 ≤ D → D ≤ N → 1 ≤ t → t ≤ N →
      |mixedMain (cutUEta η N) D t| ≤ 1 / log N ^ B := by
  have z := movingCoprime_of_summatoryMobiusPolylog summatoryMobiusPolylog
    (show (0 : ℝ) < η / 2 by linarith) (by linarith) B
  obtain ⟨n, b⟩ := eventually_atTop.mp z
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 2] with N nn np D t dp du tp tu
  have sq : N ≤ (2 * N) ^ 2 := (show N ≤ 2 * N by omega).trans (Nat.le_self_pow (by decide) _)
  apply mixed_convex_bound (Y := (2 * N) ^ 2) _ _ _ tp dp
    ((Nat.mul_le_mul du tu).trans (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)))
  intro y hy
  have v := b _ (nn.trans sq) y hy
  have e : (((2 * N) ^ 2 : ℕ) : ℝ) ^ (η / 2) = (2 * (N : ℝ)) ^ η := by
    push_cast
    rw [← rpow_natCast_mul (by positivity)]
    congr 1; push_cast; ring
  dsimp only at v
  rw [e] at v
  unfold cutUEta
  have lp : 0 < log N := log_pos (by exact_mod_cast np)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le
    (log_le_log (by positivity) (Nat.cast_le.mpr sq)) _) (abs_nonneg _)

/-- `η`-parameterized `Limits` record. -/
structure LimitsEta (η : ℝ) (N U B : ℕ) : Prop where
  pos : 2 ≤ N
  lg : 1 ≤ log N
  u : 1 ≤ U
  ul : (U : ℝ) ≤ maxUEta η N
  fee : log N ^ B ≤ smallEEta η N
  main : ∀ D t : ℕ, 1 ≤ D → D ≤ N → 1 ≤ t → t ≤ N → |mixedMain U D t| ≤ 1 / log N ^ B

theorem limitsEta_eventual {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, LimitsEta η N (cutUEta η N) B := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  have bd := (isLittleO_log_rpow_rpow_atTop (B : ℝ) (show (0 : ℝ) < η / 2 by linarith)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 2, (tendsto_log_atTop.comp t).eventually_ge_atTop 1,
    eventual_power_compare (C := (2 : ℝ) ^ η) (show η < 3 * η / 2 by linarith),
    t.eventually bd, uniform_mixed_main_eta hη0 hη1 B] with N np lg u f m
  change 1 ≤ log N at lg
  refine ⟨np, lg, ?_, ?_, ?_, m⟩
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * N by omega)) hη0.le
  · apply (Nat.floor_le (by positivity : 0 ≤ (2 * (N : ℝ)) ^ η)).trans
    rw [mul_rpow (by positivity) (by positivity)]
    exact u
  · change ‖log N ^ (B : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (η / 2)‖ at f
    simpa only [smallEEta, Real.norm_eq_abs, one_mul, rpow_natCast, abs_of_nonneg
      (pow_nonneg (by linarith : 0 ≤ log N) B),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) (η / 2))] using f

theorem farEta_below {η : ℝ} (hη0 : 0 < η) {N t : ℕ} (np : 1 ≤ N)
    (h : (t : ℝ) ≤ farEta η N) : t ≤ N :=
  Nat.cast_le.mp (h.trans (below np (by linarith)))

theorem LimitsEta.small {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) {N U B : ℕ}
    (l : LimitsEta η N U B) : U ≤ N :=
  Nat.cast_le.mp (l.ul.trans (below (by have := l.pos; omega) (by linarith)))

theorem LimitsEta.product_cap {η : ℝ} (hη0 : 0 < η) {N U B t : ℕ}
    (l : LimitsEta η N U B) (h : (t : ℝ) ≤ farEta η N) : t * U < N := by
  have p : 1 < (N : ℝ) := by exact_mod_cast l.pos
  have m := mul_le_mul h l.ul (by positivity) (by unfold farEta; positivity)
  unfold maxUEta farEta at m
  rw [← Nat.cast_mul, ← rpow_add (by positivity)] at m
  exact Nat.cast_lt.mp (m.trans_lt ((rpow_lt_rpow_of_exponent_lt p
    (by linarith : 1 / 2 - 3 * η + 3 * η / 2 < 1)).trans_eq (rpow_one _)))

theorem LimitsEta.cover {η : ℝ} {N U B t a e : ℕ}
    (l : LimitsEta η N U B) (tp : 0 < t) (h : (t : ℝ) ≤ farEta η N)
    (ep : 0 < e) (eu : (e : ℝ) ≤ smallEEta η N) (ap : 0 < a) (au : a ≤ U) :
    t * e * a ∈ rangeBVEta η N :=
  cover_eta η (by have := l.pos; omega) tp h ep eu ap ((Nat.cast_le.mpr au).trans l.ul)

def clippedEta (η : ℝ) (N m : ℕ) := if m ∈ rangeBVEta η N then discrepancy N m else 0
def pricesEta (η : ℝ) (N D r : ℕ) := ∑ e ∈ D.divisors, ∑ a ∈ Icc 1 N, clippedEta η N (D * r * e * a)

theorem clipEta_pos (η : ℝ) (N m : ℕ) : 0 ≤ clippedEta η N m := by
  unfold clippedEta; split
  · exact disc_pos _ _
  · exact le_rfl

theorem pricesEta_pos (η : ℝ) (N D r : ℕ) : 0 ≤ pricesEta η N D r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => clipEta_pos _ _ _

theorem weighted_disc_control_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (K B : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∑ m ∈ rangeBVEta η N, tau m ^ K * discrepancy N m) ≤
      7 * gain N B * (2 * log N) ^ (2 ^ (2 * K + 1) : ℕ) := by
  filter_upwards [negligible_to_gain (small_discrepancy_negligible_eta hη0 hη1) (2 * B),
    eventually_ge_atTop 1, (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with N ne np hl
  change 1 ≤ log N at hl
  have lp := zero_lt_one.trans_le hl
  have sub : rangeBVEta η N ⊆ Icc 1 N := Icc_subset_Icc_right (Nat.floor_le_of_le
    (below np (by linarith)))
  calc
    _ ≤ ∑ m ∈ rangeBVEta η N, (log N ^ B * discrepancy N m +
          6 * gain N B * (tau m ^ (2 * K + 1) / m)) := by
      apply sum_le_sum; intro m hm
      have mp := (mem_Icc.mp hm).1
      have tp : 0 ≤ tau m := by unfold tau; positivity
      by_cases lt : tau m ^ K ≤ log N ^ B
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right lt (disc_pos N m))
          (by unfold gain; positivity)
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (disc_pos _ _))
      calc
        _ ≤ (tau m) ^ K * ((tau m) ^ K / log N ^ B) * (6 * N * (tau m / m)) :=
          mul_le_mul (le_mul_of_one_le_right (by positivity)
            ((one_le_div (by positivity)).mpr (not_le.mp lt).le)) (disc_trivial np mp)
            (disc_pos _ _) (by positivity)
        _ = _ := by unfold gain; rw [pow_succ, pow_mul]; ring
    _ = log N ^ B * totalBVEta η N + 6 * gain N B * (∑ m ∈ rangeBVEta η N, tau m ^ (2 * K + 1) / m) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ log N ^ B * gain N (2 * B) + 6 * gain N B * (2 * log N) ^ (2 ^ (2 * K + 1) : ℕ) :=
      add_le_add (mul_le_mul_of_nonneg_left ne (by positivity))
        (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
          (by unfold tau; intros; positivity)).trans (harmonic_bound (2 * K + 1) np hl))
          (by unfold gain; positivity))
    _ ≤ _ := by
      rw [show log N ^ B * gain N (2 * B) = gain N B by
        unfold gain; rw [mul_comm 2 B, pow_mul]; field_simp]
      have v := le_mul_of_one_le_right (gain_nn (B := B) hl)
        (one_le_pow₀ (n := (2 ^ (2 * K + 1) : ℕ)) (by linarith : 1 ≤ 2 * log N))
      linarith

theorem discrepancy_price_eta {η : ℝ} {N D t U B e a : ℕ} (l : LimitsEta η N U B)
    (tp : 0 < t) (h : (t : ℝ) ≤ farEta η N) (dp : 0 < D)
    (he : e ∈ D.divisors) (ha : a ∈ cols U D) :
    discrepancy N (t * e * a) ≤ clippedEta η N (t * e * a) +
      6 * gain N B * wt t * tau D * wt a := by
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 dp
  obtain ⟨ap, au⟩ := mem_Icc.mp (mem_filter.mp ha).1
  have lp := zero_lt_one.trans_le l.lg
  by_cases s : (e : ℝ) ≤ smallEEta η N
  · rw [clippedEta, if_pos (l.cover tp h ep s ap au)]
    exact le_add_of_nonneg_right (by unfold gain wt tau; positivity)
  apply le_add_of_nonneg_of_le (clipEta_pos _ _ _)
  have hp := l.pos
  have u := tau_divides dp (Nat.mem_divisors.mp he).1
  have ue : wt e ≤ tau D / log N ^ B := by
    change tau e / (e : ℝ) ≤ _
    have p := l.fee.trans (not_le.mp s).le
    have td := zero_le_one.trans (tau_pos dp)
    gcongr
  apply (disc_trivial (show 0 < N by omega) (show 0 < t * e * a from Nat.mul_pos (Nat.mul_pos tp ep) ap)).trans
  have p := (wt_mul (t * e) a).trans (mul_le_mul_of_nonneg_right
    ((wt_mul t e).trans (mul_le_mul_of_nonneg_left ue (wt_nonneg t))) (wt_nonneg a))
  calc
    _ ≤ 6 * N * (wt t * (tau D / log N ^ B) * wt a) :=
      mul_le_mul_of_nonneg_left p (by positivity)
    _ = _ := by unfold gain; ring

/-- `comparison_cost` generalized to arbitrary `η ∈ (0, 1 / 10)`. -/
theorem comparison_cost_eta {η : ℝ} (hη0 : 0 < η) {N D t U B e : ℕ}
    (l : LimitsEta η N U B) (tp : 0 < t) (h : (t : ℝ) ≤ farEta η N)
    (dp : 0 < D) (dv : D ∣ t) (he : e ∈ D.divisors) :
    |∑ a ∈ cols U D, (μ a : ℝ) * (primeMass N / (t * e * a).totient)| ≤
      4 * gain N B * wt t * tau D := by
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 dp
  have tep := Nat.mul_pos tp ep
  have lp := zero_lt_one.trans_le l.lg
  have hp : 1 ≤ N := le_trans (by decide) l.pos
  have eq : (∑ a ∈ cols U D, (μ a : ℝ) * (primeMass N / (t * e * a).totient)) =
      primeMass N * (1 / (t * e).totient : ℝ) * mixedMain U D (t * e) := by
    unfold mixedMain cols
    rw [mul_sum]
    apply sum_congr rfl; intro a _
    have pos : 0 < ((t * e).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr tep)
    field_simp
  have dtu := Nat.le_of_dvd tp dv
  have cap := Nat.mul_le_mul_left t ((Nat.le_of_dvd dp (Nat.mem_divisors.mp he).1).trans dtu)
  have e1 : (1 : ℝ) ≤ e := by exact_mod_cast ep
  have ee : wt e ≤ tau D :=
    (div_le_self (by unfold tau; positivity : 0 ≤ tau e) e1).trans
      (tau_divides dp (Nat.mem_divisors.mp he).1)
  have tf := (totient_bound tep).trans ((wt_mul t e).trans (mul_le_mul_of_nonneg_left ee (wt_nonneg _)))
  rw [eq, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 : ℝ) / (t * e).totient by positivity)]
  calc
    _ ≤ (4 * N * (wt t * tau D)) * (1 / log N ^ B) :=
      mul_le_mul (mul_le_mul (primeMass_le hp) tf (by positivity) (by positivity))
        (l.main D (t * e) dp (dtu.trans (farEta_below hη0 hp h)) tep
          (cap.trans (far_square_eta hη0 hp h)))
        (abs_nonneg _) (by unfold wt tau; positivity)
    _ = _ := by unfold gain; ring

theorem line_price_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) {N D t U B e : ℕ}
    (l : LimitsEta η N U B) (tp : 0 < t) (h : (t : ℝ) ≤ farEta η N)
    (odd : Odd t) (dp : 0 < D) (dv : D ∣ t) (he : e ∈ D.divisors) :
    |∑ a ∈ cols U D, (μ a : ℝ) * (hits N (t * e * a)).card| ≤
      (∑ a ∈ Icc 1 N, clippedEta η N (t * e * a)) +
        10 * gain N B * wt t * tau D * (2 * log N) ^ 2 := by
  let g := fun a : ℕ => (μ a : ℝ) * (primeMass N / (t * e * a).totient)
  have lp := zero_lt_one.trans_le l.lg
  have hp : 1 ≤ N := le_trans (by decide) l.pos
  have sub : cols U D ⊆ Icc 1 N := (filter_subset _ _).trans (Icc_subset_Icc_right (l.small hη0 hη1))
  have ca : 1 ≤ (2 * log N) ^ 2 := one_le_pow₀ (by linarith [l.lg])
  have wf : (∑ a ∈ cols U D, wt a) ≤ (2 * log N) ^ 2 := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => wt_nonneg i)).trans
    simpa [wt] using harmonic_bound 1 hp l.lg
  have f := comparison_cost_eta hη0 l tp h dp dv he
  let v := ∑ a ∈ cols U D, (μ a : ℝ) * (hits N (t * e * a)).card
  let z := ∑ a ∈ cols U D, g a
  have w : |v - z| ≤ (∑ a ∈ Icc 1 N, clippedEta η N (t * e * a)) +
          6 * gain N B * wt t * tau D * (2 * log N) ^ 2 := by
    unfold v z
    calc
      _ ≤ ∑ a ∈ cols U D, (clippedEta η N (t * e * a) + 6 * gain N B * wt t * tau D * wt a) := by
        rw [← sum_sub_distrib]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum; intro a ha
        have eo : Odd e := Nat.coprime_two_right.mp
          ((Nat.coprime_two_right.mpr odd).of_dvd_left ((Nat.mem_divisors.mp he).1.trans dv))
        have ao := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).1
        have hodd_tea : Odd (t * e * a) := (odd.mul eo).mul ao
        have hdiff_eq : (μ a : ℝ) * ((hits N (t * e * a)).card : ℝ) - g a =
            (μ a : ℝ) * (((hits N (t * e * a)).card : ℝ) - primeMass N / (t * e * a).totient) := by
          unfold g; ring
        rw [hdiff_eq, abs_mul]
        apply (mul_le_of_le_one_left (abs_nonneg _) (mu_bound a)).trans
        have hd : |((hits N (t * e * a)).card : ℝ) - primeMass N / (t * e * a).totient| =
            discrepancy N (t * e * a) := by unfold discrepancy; rw [if_pos hodd_tea]
        rw [hd]
        exact discrepancy_price_eta l tp h dp he ha
      _ ≤ (∑ a ∈ Icc 1 N, clippedEta η N (t * e * a)) +
            6 * gain N B * wt t * tau D * (2 * log N) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => clipEta_pos _ _ _))
          (mul_le_mul_of_nonneg_left wf (by unfold gain wt tau; positivity))
  have b := abs_add_le (v - z) z
  rw [sub_add_cancel] at b
  apply b.trans
  apply (add_le_add w f).trans
  have p := mul_le_mul_of_nonneg_left ca (show 0 ≤ 4 * gain N B * wt t * tau D by
    unfold gain wt tau; positivity)
  linarith

theorem column_price_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) {N U B D r : ℕ}
    (l : LimitsEta η N U B) (dp : 0 < D) (rp : 0 < r)
    (h : ((D * r : ℕ) : ℝ) ≤ farEta η N) :
    |columnPrime N U D (D * r)| ≤ pricesEta η N D r +
      10 * gain N B * (2 * log N) ^ 2 * (tau D ^ 3 / D) * wt r := by
  have lp := zero_lt_one.trans_le l.lg
  by_cases odd : Odd (D * r)
  · rw [columnPrime_open N U D _ dp]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ e ∈ D.divisors, ((∑ a ∈ Icc 1 N, clippedEta η N (D * r * e * a)) +
          10 * gain N B * wt (D * r) * tau D * (2 * log N) ^ 2) := by
        apply sum_le_sum; intro e he
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _)).trans
          (line_price_eta hη0 hη1 l (Nat.mul_pos dp rp) h odd dp (dvd_mul_right D r) he)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, pricesEta]
        apply add_le_add le_rfl
        have w := mul_le_mul_of_nonneg_left (wt_mul D r)
          (show 0 ≤ 10 * gain N B * tau D * tau D * (2 * log N) ^ 2 by unfold gain tau; positivity)
        unfold wt tau at w ⊢
        convert w using 1 <;> ring
  rw [columnPrime_even odd, abs_zero]
  exact add_nonneg (pricesEta_pos _ _ _ _) (by unfold gain tau wt; positivity)

theorem four_cost_eta (η : ℝ) (N K : ℕ) :
    (∑ v ∈ four N, tau v.1.1 ^ K * clippedEta η N (modulus v)) ≤
      ∑ k ∈ rangeBVEta η N, tau k ^ (K + 4) * discrepancy N k := by
  let T := (four N).filter fun v => modulus v ∈ rangeBVEta η N
  have h (v : Quad) (hv : v ∈ T) : modulus v ∈ rangeBVEta η N := (mem_filter.mp hv).2
  have rearrange : (∑ v ∈ four N, tau v.1.1 ^ K * clippedEta η N (modulus v)) =
      ∑ v ∈ T, tau v.1.1 ^ K * discrepancy N (modulus v) := by
    simp only [T, clippedEta, sum_filter, mul_ite, mul_zero]
  rw [rearrange, ← sum_fiberwise_of_maps_to h]
  apply sum_le_sum; intro k hk
  have kp : 0 < k := (mem_Icc.mp hk).1
  let P := T.filter fun v => modulus v = k
  have divides (v : Quad) (hv : v ∈ P) :
      v.1.1 ∣ k ∧ v.1.2 ∣ k ∧ v.2.1 ∣ k ∧ v.2.2 ∣ k := by
    rw [← (mem_filter.mp hv).2]; unfold modulus
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _, dvd_mul_left _ _⟩
  have card : P.card ≤ k.divisors.card ^ 4 := by
    have sub : P ⊆ ((k.divisors ×ˢ k.divisors) ×ˢ (k.divisors ×ˢ k.divisors)) := by
      intro v hv
      simpa only [mem_product, Nat.mem_divisors, kp.ne', ne_eq, not_false_eq_true, and_true, and_assoc]
        using divides v hv
    apply (card_le_card sub).trans_eq
    simp only [card_product]; ring
  calc
    _ ≤ ∑ _v ∈ P, tau k ^ K * discrepancy N k := by
      apply sum_le_sum; intro v hv
      rw [(mem_filter.mp hv).2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ tau v.1.1 by unfold tau; positivity)
          (tau_divides kp (divides v hv).1) K) (disc_pos _ _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, pow_add, mul_comm (tau k ^ K) (tau k ^ 4), mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (show (P.card : ℝ) ≤ tau k ^ 4 by unfold tau; exact_mod_cast card)
        (mul_nonneg (show 0 ≤ tau k ^ K by unfold tau; positivity) (disc_pos N k))

theorem sum_prices_eta (η : ℝ) (N K : ℕ) :
    (∑ D ∈ Icc 1 N, ∑ r ∈ Icc 1 N, tau D ^ K * pricesEta η N D r) ≤
      ∑ k ∈ rangeBVEta η N, tau k ^ (K + 4) * discrepancy N k := by
  apply le_trans _ (four_cost_eta η N K)
  rw [four, sum_product, sum_product]
  apply sum_le_sum; intro D hd
  apply sum_le_sum; intro r _
  rw [sum_product, pricesEta, mul_sum]
  simp_rw [mul_sum]
  unfold modulus; dsimp only
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    have h := mem_Icc.mp hd
    have dvd := (Nat.mem_divisors.mp he).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd h.1, (Nat.le_of_dvd h.1 dvd).trans h.2⟩
  · intro e _ _
    exact sum_nonneg fun a _ => mul_nonneg (by unfold tau; positivity) (clipEta_pos _ _ _)

def LightEta (η : ℝ) (N K : ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ D ∈ Icc 1 N, ∀ r ∈ Icc 1 N, w D r ≠ 0 →
     ((D * r : ℕ) : ℝ) ≤ farEta η N ∧ |w D r| ≤ tau D ^ K

theorem sum_columns_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) {N U B K : ℕ}
    (l : LimitsEta η N U B) {w : ℕ → ℕ → ℝ} (s : LightEta η N K w) :
    |stripSum N U w| ≤
      (∑ m ∈ rangeBVEta η N, tau m ^ (K + 4) * discrepancy N m) +
      10 * gain N B * (2 * log N) ^ (2 + (2 ^ (K + 3) : ℕ) + 2) := by
  have lp := zero_lt_one.trans_le l.lg
  have np : 0 < N := lt_of_lt_of_le (by decide) l.pos
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ D ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (tau D ^ K * pricesEta η N D r +
         10 * gain N B * (2 * log N) ^ 2 * (tau D ^ (K + 3) / D) * wt r) := by
      apply sum_le_sum; intro D hd
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum; intro r hr
      by_cases z : w D r = 0
      · rw [z, zero_mul, abs_zero]
        exact add_nonneg (mul_nonneg (by unfold tau; positivity) (pricesEta_pos _ _ _ _))
          (by unfold tau gain wt; positivity)
      obtain ⟨h, b⟩ := s D hd r hr z
      rw [abs_mul]
      apply (mul_le_mul b (column_price_eta hη0 hη1 l (mem_Icc.mp hd).1 (mem_Icc.mp hr).1 h)
        (abs_nonneg _) (by unfold tau; positivity)).trans
      rw [pow_add]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      apply add_le_add
      · simpa only [← mul_sum] using sum_prices_eta η N K
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
      apply mul_le_mul _ _ (sum_nonneg fun r _ => wt_nonneg _) (by unfold gain; positivity)
      · exact mul_le_mul_of_nonneg_left (harmonic_bound (K + 3) np l.lg) (by unfold gain; positivity)
      · simpa only [wt, pow_one, show (2 ^ 1 : ℕ) = 2 by decide] using harmonic_bound 1 np l.lg

theorem actual_rows_negligible_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    {K : ℕ} {w : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ᶠ N : ℕ in atTop, LightEta η N K (w N)) :
    negligible (fun N => stripSum N (cutUEta η N) (w N)) := by
  have hη_half : η < 1 / 2 := by linarith
  let a : ℕ := 2 ^ (2 * (K + 4) + 1)
  let b : ℕ := 2 + 2 ^ (K + 3) + 2
  apply absorb 17 (a + b)
  intro B
  filter_upwards [h, limitsEta_eventual hη0 (by linarith) B,
    weighted_disc_control_eta hη0 hη_half (K + 4) B] with N hs l u
  apply (sum_columns_eta hη0 hη_half l hs).trans
  have v : 1 ≤ 2 * log N := by linarith [l.lg]
  have o := gain_nn (B := B) l.lg
  have pa := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (Nat.le_add_right a b))
    (show 0 ≤ 7 * gain N B by positivity)
  have pb := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (Nat.le_add_left b a))
    (show 0 ≤ 10 * gain N B by positivity)
  change _ ≤ 7 * gain N B * (2 * log N) ^ a at u
  change _ + 10 * gain N B * (2 * log N) ^ b ≤ _
  linarith only [u, pa, pb]

def lowEta (η : ℝ) (w : ℕ → ℕ → ℝ) (N D : ℕ) := if (D : ℝ) ≤ ceilingDEta η N then w N D else 0
def selectedIEta (η : ℝ) (N : ℕ) (_D r : ℕ) := r ≤ cutUEta η N

def narrowEta (η : ℝ) (N : ℕ) (w : ℕ → ℝ) (use : ℕ → ℕ → Prop) :=
  ∀ D r : ℕ, 0 < D → 0 < r → w D ≠ 0 → use D r → ((D * r : ℕ) : ℝ) ≤ farEta η N

theorem rowWeight_light_eta {η : ℝ} {N K : ℕ} {w : ℕ → ℝ} {use : ℕ → ℕ → Prop}
    (n : narrowEta η N w use) (g : divisorWeights N K w) :
    LightEta η N K (rowWeight w use) := by
  intro D hD r hr ne
  unfold rowWeight at *
  split at ne
  next p =>
    rw [if_pos p]
    have nz : w D ≠ 0 := fun eq => ne (by simp [eq])
    refine ⟨n D r (mem_Icc.mp hD).1 (mem_Icc.mp hr).1 nz p.1, ?_⟩
    rw [abs_neg, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (mu_bound r)).trans
      ((mul_le_of_le_one_right (by positivity) (mu_bound D)).trans (g D hD))
  exact (ne rfl).elim

theorem weighted_to_strip_eta {η : ℝ} (hη0 : 0 < η) (U : ℕ) {N : ℕ}
    {w : ℕ → ℝ} {use : ℕ → ℕ → Prop}
    (np : 1 ≤ N) (n : narrowEta η N w use) :
    ∑ q ∈ band N, applyRow w (selectedShort U use) (companion q) =
      stripSum N U (rowWeight w use) := by
  have adj (q : ℕ) (hq : q ∈ band N) :=
    weighted_divisors U w use
      (show 0 < companion q by have := (mem_filter.mp hq).2.pos; unfold companion; omega)
      (show companion q ≤ 2 * N by have := (mem_Ioc.mp (mem_filter.mp hq).1).2; unfold companion; omega)
  rw [sum_congr rfl adj, sum_comm]
  have sub : Icc 1 N ⊆ Icc 1 (2 * N) := Icc_subset_Icc_right (by omega)
  have z (D r : ℕ) (hd : D ∈ Icc 1 (2 * N)) (hr : r ∈ Icc 1 (2 * N))
      (l : N < D * r) : rowWeight w use D r = 0 := by
    unfold rowWeight; split
    next p =>
      by_cases b : w D = 0
      · simp [b]
      exact (l.not_ge (farEta_below hη0 np (n D r (mem_Icc.mp hd).1 (mem_Icc.mp hr).1 b p.1))).elim
    rfl
  unfold stripSum
  rw [← sum_subset sub (f := fun D => ∑ q ∈ band N, ∑ r ∈ Icc 1 (2 * N),
      rowWeight w use D r * clean U D (D * r) (companion q))]
  · apply sum_congr rfl; intro D hd
    rw [sum_comm]
    rw [← sum_subset sub (f := fun r => ∑ q ∈ band N,
      rowWeight w use D r * clean U D (D * r) (companion q))]
    · simp only [columnPrime, mul_sum]
    intro r hr nt
    have h : N < r := lt_of_not_ge (fun h => nt (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, h⟩))
    simp only [z _ _ (sub hd) hr (h.trans_le (Nat.le_mul_of_pos_left _ (mem_Icc.mp hd).1)),
      zero_mul, sum_const_zero]
  intro D hd nt
  have h : N < D := lt_of_not_ge (fun h => nt (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩))
  apply sum_eq_zero; intro q _
  apply sum_eq_zero; intro r hr
  rw [z _ _ hd hr (h.trans_le (Nat.le_mul_of_pos_right _ (mem_Icc.mp hr).1)), zero_mul]

theorem last_long_eta {η : ℝ} (hη0 : 0 < η) {N D r m : ℕ}
    (l : LimitsEta η N (cutUEta η N) 0)
    (ge : N ≤ m) (dm : D ∣ m) (dr : r ∣ m / D)
    (h : ((D * r : ℕ) : ℝ) ≤ farEta η N) : cutUEta η N < m / D / r := by
  have eq : D * r * (m / D / r) = m := by rw [mul_assoc, Nat.mul_div_cancel' dr, Nat.mul_div_cancel' dm]
  by_contra! b
  exact ((l.product_cap hη0 h).trans_le ge).not_ge
    (eq.symm.trans_le (Nat.mul_le_mul_left (D * r) b))

theorem low_narrow_eta {η : ℝ} (hη0 : 0 < η) (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, narrowEta η N (lowEta η w N) (selectedIEta η N) := by
  filter_upwards [typeI_level_eta hη0] with N u
  intro D r _ _ ne b
  have c : (D : ℝ) ≤ ceilingDEta η N := by
    by_contra h
    exact ne (if_neg h)
  rw [Nat.cast_mul]
  exact (mul_le_mul c (Nat.cast_le.mpr b) (by positivity) (by unfold ceilingDEta; positivity)).trans u

theorem low_bounded_eta {η : ℝ} {N K : ℕ} {w : ℕ → ℕ → ℝ} (h : divisorWeights N K (w N)) :
    divisorWeights N K (lowEta η w N) := by
  intro D hd
  unfold lowEta
  split
  · exact h _ hd
  · rw [abs_zero]; unfold tau; positivity

theorem low_rewrite_eta {η : ℝ} (hη0 : 0 < η) (s : Predicates) {N D m : ℕ}
    (l : LimitsEta η N (cutUEta η N) 0)
    (cap : ceilingDEta η N * (cutUEta η N : ℝ) ≤ farEta η N)
    (ge : N ≤ m) (hd : D ∣ m) (lo : (D : ℝ) ≤ ceilingDEta η N) :
    typeI (actualCutEta η s N) D (m / D) =
      selectedShort (cutUEta η N) (selectedIEta η N) D (m / D) := by
  rw [typeI, initial_formula, selectedShort]
  apply sum_congr rfl; intro r hr
  change initial (cutUEta η N) r (m / D / r) =
    if selectedIEta η N D r then -(μ r) * short (cutUEta η N) (m / D / r) else 0
  by_cases b : r ≤ cutUEta η N
  · have les : ((D * r : ℕ) : ℝ) ≤ farEta η N := by
      rw [Nat.cast_mul]
      exact (mul_le_mul lo (Nat.cast_le.mpr b) (by positivity) (by unfold ceilingDEta; positivity)).trans cap
    have a := last_long_eta hη0 l ge hd (Nat.mem_divisors.mp hr).1 les
    have one : m / D / r ≠ 1 := by have := l.u; omega
    rw [if_pos (show selectedIEta η N D r from b)]
    simp [initial, smallMu, b, one]
  rw [if_neg (show ¬selectedIEta η N D r from b)]
  simp [initial, smallMu, b]

theorem low_to_strip_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (s : Predicates) (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, term (actualCutEta η s) (lowEta η w) typeI N =
      stripSum N (cutUEta η N) (rowWeight (lowEta η w N) (selectedIEta η N)) := by
  filter_upwards [limitsEta_eventual hη0 hη1 0, typeI_level_eta hη0, low_narrow_eta hη0 w]
    with N l h n
  rw [← weighted_to_strip_eta hη0 (cutUEta η N) (by have := l.pos; omega) n]
  apply sum_congr rfl; intro q hq
  apply weighted_replacement
  intro D hd ne
  exact low_rewrite_eta hη0 s l h (companion_range hq).1 hd (le_of_not_gt fun a => ne (if_neg a.not_ge))

/-- Complete `η`-parameterized `actual_low_typeI` for arbitrary `η ∈ (0, 1 / 10)`
(reaching low Type I cutoff `1 / 2 - 6 * η` unconditionally from `primeCountingBV`
and `summatoryMobiusPolylog`). -/
theorem actual_low_typeI_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (s : Predicates) {K : ℕ} {w : ℕ → ℕ → ℝ} (b : moderate K w) :
    negligible (term (actualCutEta η s) (lowEta η w) typeI) := by
  apply actual_negligible_of_agree _ (low_to_strip_eta hη0 (by linarith) s w)
  apply actual_rows_negligible_eta hη0 hη1 (K := K)
  filter_upwards [b, low_narrow_eta hη0 w] with N g h
  exact rowWeight_light_eta h (low_bounded_eta g)

end
end Erdos287PrimeTheory.Scheme24UnconditionalMain
