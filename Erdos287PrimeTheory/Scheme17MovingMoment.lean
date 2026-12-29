import Erdos287PrimeTheory.Scheme17MovingInputs

/-! From moving intervals to the vertical estimate. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {N t B d : ℕ} {c θ : ℝ}

def gain (N B : ℕ) : ℝ := (N:ℝ)/log N ^ B

def wt (t : ℕ) : ℝ := (t.divisors.card:ℝ)/t

def Discrepancy (c θ : ℝ) (N B : ℕ) : Prop :=
  ∀ d ∈ moduli θ N, ∀ l u : ℕ, l ≤ u → u ≤ N →
    |movingError c N d l u| * d * log N ^ B ≤ N

theorem one_tau (hp : 0 < t) : 1 ≤ (t.divisors.card:ℝ) := by
  exact_mod_cast (show 1 ≤ t.divisors.card from card_pos.mpr ⟨t,Nat.mem_divisors_self t hp.ne'⟩)

theorem wt_nonneg (t : ℕ) : 0 ≤ wt t := by unfold wt; positivity

theorem totient_bound (hp : 0 < t) : 1/(t.totient:ℝ) ≤ wt t := by
  have tp : 0 < (t:ℝ) := by positivity
  have ph : 0 < (t.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  rw [wt,div_le_div_iff₀ ph tp,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient t

theorem gain_nn (h : 1 ≤ log N) : 0 ≤ gain N B := by
  have := zero_lt_one.trans_le h
  unfold gain
  positivity

theorem big_gain (B : ℕ) : ∀ᶠ N : ℕ in atTop, 1 ≤ gain N B := by
  have hz := (isLittleO_log_rpow_rpow_atTop (B:ℝ)
    (by norm_num : (0:ℝ) < 1)).bound (show (0:ℝ) < 1 by norm_num)
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [t.eventually hz,(tendsto_log_atTop.comp t).eventually_ge_atTop 1]
    with N h hL
  change 1 ≤ log N at hL
  have lp := zero_lt_one.trans_le hL
  rw [gain,one_le_div (by positivity : 0 < log N ^ B)]
  simpa only [rpow_one,rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lp.le B),
    one_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)] using h

theorem absorb {f : ℕ → ℝ} (A : ℝ) (K : ℕ)
    (h : ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, |f N| ≤ A * gain N B * (2*log N)^K) :
    negligible f := by
  intro B c hc
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [h (B+K+1),(tendsto_log_atTop.comp t).eventually_ge_atTop 1,
    (tendsto_log_atTop.comp t).eventually_ge_atTop (A*2^K/c)] with N hn hL hA
  change 1 ≤ log N at hL
  change A*2^K/c ≤ log N at hA
  have lp := zero_lt_one.trans_le hL
  calc
    _ ≤ A * gain N (B+K+1) * (2*log N)^K * log N^B :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = A*2^K/log N * N := by rw [gain,pow_succ,pow_add,mul_pow]; field_simp
    _ ≤ c*N := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ lp).mpr (by simpa [mul_comm] using (div_le_iff₀ hc).mp hA))
      (Nat.cast_nonneg _)

theorem err_le (dis : Discrepancy c θ N B) (hl : 1 ≤ log N)
    (hd : d ∈ moduli θ N) {l u : ℕ} (le : l ≤ u) (un : u ≤ N) :
    |movingError c N d l u| ≤ gain N B / d := by
  have dp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have lp := zero_lt_one.trans_le hl
  rw [gain,le_div_iff₀ (by positivity : (0:ℝ)<d),le_div_iff₀ (by positivity)]
  exact dis d hd l u le un

theorem harmonic_bound (k : ℕ) (hn : 0<N) (hl : 1 ≤ log N) :
    ∑ d ∈ Icc 1 N, (d.divisors.card:ℝ)^k/d ≤ (2*log N)^(2^k : ℕ) := by
  have nn := zero_lt_one.trans_le hl
  exact (Erdos287.Scheme16Div.harmonic k N hn).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

end Moving

open Moving

theorem vertical_of_moving {c : ℝ} (dis : MovingIntervals c) : Vertical c := by
  intro θ ht hu
  apply absorb 1 1
  intro B
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [dis θ ht hu B,(tendsto_log_atTop.comp t).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hd hl hn
  change 1 ≤ log N at hl
  have nn := gain_nn (B:=B) hl
  have sub : moduli θ N ⊆ Icc 1 N := by
    have le := rpow_le_rpow_of_exponent_le
      (show 1 ≤ (N:ℝ) by exact_mod_cast hn) hu.le
    rw [rpow_one] at le
    exact (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.floor_le_of_le le))
  rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),one_mul,pow_one]
  calc
    _ ≤ ∑ d ∈ moduli θ N, gain N B * (1/d:ℝ) := by
      apply sum_le_sum
      intro d dd
      have eq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc,mem_Icc]; omega
      simpa only [movingError,eq,Nat.cast_zero,sub_zero,verticalError,mul_one_div]
        using err_le (B:=B) (c:=c) (θ:=θ) hd hl dd (Nat.zero_le N) le_rfl
    _ ≤ ∑ d ∈ Icc 1 N, gain N B * (1/d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa using harmonic_bound 0 hn hl) nn

end
end Erdos287PrimeTheory.Fusion
