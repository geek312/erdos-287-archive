import Erdos287PrimeTheory.Scheme19ActualBV

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open ElliottHalberstamConjecture
def rangeBV (N : ℕ) := Icc 1 ⌊(N:ℝ)^(4999/10000:ℝ)⌋₊
def totalBV (N : ℕ) := ∑ m ∈ rangeBV N, discrepancy N m

theorem eventual_power_compare {x y C : ℝ} (lt : x < y) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^x ≤ (N:ℝ)^y := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr lt)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C,eventually_gt_atTop 0] with N h n
  change C ≤ (N:ℝ)^(y-x) at h
  rwa [rpow_sub (by positivity),le_div_iff₀ (by positivity)] at h

theorem small_discrepancy_negligible : negligible totalBV := by
  intro B c cp
  let θ : ℝ := 9999/20000
  obtain ⟨C,hC,est⟩ := Erdos287GapTheory.primeCountingBV θ (by unfold θ;norm_num)
    (↑(B+1:ℕ)) (by positivity)
  have θp : 0 ≤ θ := by unfold θ;norm_num
  have lim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 8,lim.eventually_ge_atTop 1,
    lim.eventually_ge_atTop (2*log 3),lim.eventually_ge_atTop ((C+C*2^(B+1))/c),
    eventual_power_compare (x:=4999/10000) (y:=θ) (C:=3^θ) (by unfold θ;norm_num)]
    with N hn hl hlog hbig hcut
  change 1 ≤ log N at hl
  change 2*log 3 ≤ log N at hlog
  change (C+C*2^(B+1))/c ≤ log N at hbig
  have np : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h : (N:ℝ)/3 ≤ ((N/2:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : N ≤ N/2*3)
  have lo : (N:ℝ)^(4999/10000:ℝ) ≤ ((N/2:ℕ):ℝ)^θ := by
    apply le_trans _ (rpow_le_rpow (by positivity) h θp)
    rw [div_rpow (by positivity) (by norm_num),le_div_iff₀ (by positivity),mul_comm]
    exact hcut
  have gl : log N/2 ≤ log ((N/2:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by positivity) h)
    rw [log_div (by positivity) (by norm_num)]
    linarith
  have aux (x : ℕ) (xp : 2 < x) (l : (N:ℝ)^(4999/10000:ℝ) ≤ (x:ℝ)^θ) :
      ∑ m ∈ rangeBV N, E x m ≤ C*x/log x^(B+1) := by
    have z := est x xp
    rw [rpow_natCast] at z
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono l))
      (fun i hi _ => actual_E_nonneg _ _ (mem_Icc.mp hi).1)).trans z
  have a := aux N (by omega) (lo.trans (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (Nat.div_le_self N 2)) θp))
  have b := aux (N/2) (by omega) lo
  have lp : 0 < log N := by linarith
  have s : C*((N/2:ℕ):ℝ)/log ((N/2:ℕ):ℝ)^(B+1) ≤ C*2^(B+1)*N/log N^(B+1) := by
    calc
      _ ≤ C*N/(log N/2)^(B+1) := by gcongr; exact Nat.div_le_self _ _
      _ = _ := by rw [div_pow];field_simp
  have e : totalBV N ≤ C*N/log N^(B+1) + C*2^(B+1)*N/log N^(B+1) :=
    (sum_le_sum (s:=rangeBV N) (fun i hi => dyadic_discrepancy N i (mem_Icc.mp hi).1)).trans
      (by rw [sum_add_distrib]; exact add_le_add a (b.trans s))
  rw [abs_of_nonneg (show 0 ≤ totalBV N from sum_nonneg fun m _ => disc_pos _ _)]
  apply (mul_le_mul_of_nonneg_right e (pow_nonneg lp.le _)).trans
  rw [←add_div,pow_succ,div_mul_eq_mul_div]
  have p := (div_le_iff₀ cp).mp hbig
  have l := mul_le_mul_of_nonneg_right p (pow_nonneg lp.le B)
  field_simp
  rw [pow_succ] at l ⊢
  linarith

theorem negligible_to_gain {f : ℕ → ℝ} (h : negligible f) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, f N ≤ gain N B := by
  filter_upwards [h B 1 zero_lt_one,(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 0] with N b p
  change 0 < log N at p
  apply (le_abs_self _).trans
  rw [gain,le_div_iff₀ (by positivity)]
  simpa using b

theorem weighted_disc_control (K B : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∑ m ∈ rangeBV N, tau m ^ K * discrepancy N m) ≤
      7*gain N B * (2*log N)^(2^(2*K+1):ℕ) := by
  filter_upwards [negligible_to_gain small_discrepancy_negligible (2*B),
    eventually_ge_atTop 1,(tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with N ne np hl
  change 1 ≤ log N at hl
  have lp := zero_lt_one.trans_le hl
  have sub : rangeBV N ⊆ Icc 1 N := Icc_subset_Icc_right (Nat.floor_le_of_le
    (below np (by norm_num)))
  calc
    _ ≤ ∑ m ∈ rangeBV N, (log N ^ B * discrepancy N m +
          6 * gain N B * (tau m ^ (2*K+1)/m)) := by
      apply sum_le_sum
      intro m hm
      have mp := (mem_Icc.mp hm).1
      have tp : 0 ≤ tau m := by unfold tau; positivity
      by_cases lt : tau m ^ K ≤ log N ^ B
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right lt (disc_pos N m))
          (by unfold gain;positivity)
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (disc_pos _ _))
      calc
        _ ≤ (tau m)^K*((tau m)^K/log N^B)*(6*N*(tau m/m)) :=
          mul_le_mul (le_mul_of_one_le_right (by positivity)
            ((one_le_div (by positivity)).mpr (not_le.mp lt).le)) (disc_trivial np mp)
            (disc_pos _ _) (by positivity)
        _ = _ := by unfold gain; rw [pow_succ,pow_mul];ring
    _ = log N ^ B * totalBV N + 6*gain N B * (∑ m ∈ rangeBV N, tau m^(2*K+1)/m) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum];rfl
    _ ≤ log N ^ B * gain N (2*B) + 6*gain N B * (2*log N)^(2^(2*K+1):ℕ) :=
      add_le_add (mul_le_mul_of_nonneg_left ne (by positivity))
        (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
          (by unfold tau;intros;positivity)).trans (harmonic_bound (2*K+1) np hl)) (by unfold gain; positivity))
    _ ≤ _ := by
      rw [show log N ^ B * gain N (2*B) = gain N B by unfold gain;rw [mul_comm 2 B,pow_mul];field_simp]
      have v := le_mul_of_one_le_right (gain_nn (B:=B) hl)
        (one_le_pow₀ (n:=(2^(2*K+1):ℕ)) (by linarith : 1 ≤ 2*log N))
      linarith

end
end Erdos287PrimeTheory.Scheme19Actual
