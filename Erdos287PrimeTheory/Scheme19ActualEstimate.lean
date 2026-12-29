import Erdos287PrimeTheory.Scheme19ActualLabels
import Erdos287PrimeTheory.Scheme19ActualParameters

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {N D t U B e a : ℕ}

theorem discrepancy_price (l : Limits N U B)
    (tp : 0 < t) (h : (t:ℝ) ≤ far N) (dp : 0 < D)
    (he : e ∈ D.divisors) (ha : a ∈ cols U D) :
    discrepancy N (t*e*a) ≤ clipped N (t*e*a) +
      6 * gain N B * wt t * tau D * wt a := by
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 dp
  obtain ⟨ap,au⟩ := mem_Icc.mp (mem_filter.mp ha).1
  have lp := zero_lt_one.trans_le l.lg
  by_cases s : (e:ℝ) ≤ smallE N
  · rw [clipped,if_pos (l.cover tp h ep s ap au)]
    exact le_add_of_nonneg_right (by unfold gain wt tau; positivity)
  apply le_add_of_nonneg_of_le (clip_pos _ _)
  have hp := l.pos
  have u := tau_divides dp (Nat.mem_divisors.mp he).1
  have ue : wt e ≤ tau D / log N ^ B :=
    by
      change tau e / (e:ℝ) ≤ _
      have p := l.fee.trans (not_le.mp s).le
      have td := zero_le_one.trans (tau_pos dp)
      gcongr
  apply (disc_trivial (show 0 < N by omega) (show 0 < t*e*a by exact Nat.mul_pos (Nat.mul_pos tp ep) ap)).trans
  have p := (wt_mul (t*e) a).trans (mul_le_mul_of_nonneg_right
    ((wt_mul t e).trans (mul_le_mul_of_nonneg_left ue (wt_nonneg t))) (wt_nonneg a))
  calc
    _ ≤ 6*N * (wt t * (tau D / log N ^ B) * wt a) :=
      mul_le_mul_of_nonneg_left p (by positivity)
    _ = _ := by unfold gain; ring

theorem comparison_cost (l : Limits N U B)
    (tp : 0 < t) (h : (t:ℝ) ≤ far N) (dp : 0 < D) (dv : D ∣ t)
    (he : e ∈ D.divisors) :
    |∑ a ∈ cols U D, (μ a:ℝ) * (primeMass N / (t*e*a).totient)| ≤
      4 * gain N B * wt t * tau D := by
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 dp
  have tep := Nat.mul_pos tp ep
  have lp := zero_lt_one.trans_le l.lg
  have hp : 1 ≤ N := le_trans (by decide) l.pos
  have eq : (∑ a ∈ cols U D, (μ a:ℝ) * (primeMass N / (t*e*a).totient)) =
      primeMass N * (1 / (t*e).totient : ℝ) * mixedMain U D (t*e) := by
    unfold mixedMain cols
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    have pos : 0 < ((t*e).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr tep)
    field_simp
  have dtu := Nat.le_of_dvd tp dv
  have cap := Nat.mul_le_mul_left t ((Nat.le_of_dvd dp (Nat.mem_divisors.mp he).1).trans dtu)
  have e1 : (1:ℝ) ≤ e := by exact_mod_cast ep
  have ee : wt e ≤ tau D :=
    (div_le_self (by unfold tau; positivity : 0 ≤ tau e) e1).trans
      (tau_divides dp (Nat.mem_divisors.mp he).1)
  have tf := (totient_bound tep).trans ((wt_mul t e).trans (mul_le_mul_of_nonneg_left ee (wt_nonneg _)))
  rw [eq,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (1:ℝ)/(t*e).totient by positivity)]
  calc
    _ ≤ (4*N * (wt t * tau D)) * (1/log N^B) :=
      mul_le_mul (mul_le_mul (primeMass_le hp) tf (by positivity) (by positivity))
        (l.main D (t*e) dp (dtu.trans (far_below hp h)) tep (cap.trans (far_square hp h)))
        (abs_nonneg _) (by unfold wt tau; positivity)
    _ = _ := by unfold gain; ring

theorem line_price (l : Limits N U B) (tp : 0 < t) (h : (t:ℝ) ≤ far N)
    (odd : Odd t) (dp : 0 < D) (dv : D ∣ t) (he : e ∈ D.divisors) :
    |∑ a ∈ cols U D, (μ a:ℝ)*(hits N (t*e*a)).card| ≤
      (∑ a ∈ Icc 1 N, clipped N (t*e*a)) + 10*gain N B * wt t * tau D * (2*log N)^2 := by
  let g := fun a : ℕ => (μ a:ℝ)*(primeMass N/(t*e*a).totient)
  have lp := zero_lt_one.trans_le l.lg
  have hp : 1 ≤ N := le_trans (by decide) l.pos
  have sub : cols U D ⊆ Icc 1 N := (filter_subset _ _).trans (Icc_subset_Icc_right l.small)
  have ca : 1 ≤ (2*log N)^2 := one_le_pow₀ (by linarith [l.lg])
  have wf : (∑ a ∈ cols U D, wt a) ≤ (2*log N)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => wt_nonneg i)).trans
    simpa [wt] using harmonic_bound 1 hp l.lg
  have f := comparison_cost l tp h dp dv he
  let v := ∑ a ∈ cols U D, (μ a:ℝ)*(hits N (t*e*a)).card
  let z := ∑ a ∈ cols U D, g a
  have w : |v-z| ≤ (∑ a ∈ Icc 1 N, clipped N (t*e*a)) +
          6 * gain N B * wt t * tau D * (2*log N)^2 := by
    unfold v z
    calc
      _ ≤ ∑ a ∈ cols U D, (clipped N (t*e*a)+6 * gain N B * wt t * tau D * wt a) := by
        rw [←sum_sub_distrib]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro a ha
        have eo : Odd e := Nat.coprime_two_right.mp
          ((Nat.coprime_two_right.mpr odd).of_dvd_left ((Nat.mem_divisors.mp he).1.trans dv))
        have ao := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).1
        apply le_trans _ (discrepancy_price l tp h dp he ha)
        unfold g
        rw [←mul_sub,abs_mul,discrepancy,if_pos ((odd.mul eo).mul ao)]
        exact mul_le_of_le_one_left (abs_nonneg _) (mu_bound a)
      _ ≤ (∑ a ∈ Icc 1 N, clipped N (t*e*a)) +
            6 * gain N B * wt t * tau D * (2*log N)^2 := by
        rw [sum_add_distrib,←mul_sum]
        exact add_le_add (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => clip_pos _ _))
          (mul_le_mul_of_nonneg_left wf (by unfold gain wt tau;positivity))
  change |v| ≤ _
  have b := (abs_add_le (v-z) z)
  rw [sub_add_cancel] at b
  apply b.trans
  apply (add_le_add w f).trans
  have p := mul_le_mul_of_nonneg_left ca (show 0 ≤ 4 * gain N B * wt t * tau D by
    unfold gain wt tau; positivity)
  linarith

end
end Erdos287PrimeTheory.Scheme19Actual
