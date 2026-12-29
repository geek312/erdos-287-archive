import Erdos287.Scheme15Divisor
import Erdos287PrimeTheory.Scheme19ActualHarmonicLocal

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287 Erdos287PrimeTheory.Chen
variable {N D q K : ℕ} {w : ℕ → ℕ → ℝ}

/-- Reciprocal cost of the high sieve coefficients. -/
def highHarmonic (w : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∑ D ∈ Icc 1 (2*N), |high w N D|/D

def lightTail (w : ℕ → ℕ → ℝ) :=
  ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, highHarmonic w N * log N ^ B ≤ 1

theorem harmonic_one_row (C : Cut) (u : ℕ → ℝ) (hq : q ∈ band N) :
    |applyRow u (typeI C) (companion q)| ≤
      ∑ D ∈ Icc 1 (2*N), if D ∣ companion q then
        |u D| * 3 * tau (companion q/D)^2 else 0 := by
  have p := (mem_filter.mp hq).2.pos
  have mp : 0 < companion q := by unfold companion;omega
  rw [applyRow,divisors_cut _ mp (companion_range hq).2.le]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro D _
  by_cases dv : D ∣ companion q
  · rw [if_pos dv,if_pos dv]
    split
    · rw [abs_mul,abs_mul, mul_assoc |u D| 3]
      apply mul_le_mul _ (shortPart_trivial C.U (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) mp))
        (abs_nonneg _) (abs_nonneg _)
      exact mul_le_of_le_one_right (abs_nonneg _) (mu_bound D)
    rw [abs_zero];positivity
  rw [if_neg dv,if_neg dv,abs_zero]

theorem harmonic_typeI_bound (s : Predicates) (w : ℕ → ℕ → ℝ)
    (np : 0 < N) (hl : 1 ≤ log N) :
    |term (actualCut s) (high w) typeI N| ≤ 6*N*(4*log N)^4*highHarmonic w N := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun q hq => harmonic_one_row (actualCut s N) (high w N) hq)).trans
  rw [sum_comm,highHarmonic,mul_sum]
  apply sum_le_sum
  intro D hd
  have dp := (mem_Icc.mp hd).1
  rw [←sum_filter,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (harmonic_companion_column N dp hl np)
    (show 0 ≤ |high w N D| * 3 by positivity)).trans
  exact le_of_eq (by ring)

theorem typeI_from_harmonic (s : Predicates) (tail : lightTail w) :
    negligible (term (actualCut s) (high w) typeI) := by
  apply absorb 96 4
  intro B
  filter_upwards [tail B, eventually_gt_atTop 0,(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with N h n l
  change 1 ≤ log N at l
  have lp := zero_lt_one.trans_le l
  apply (harmonic_typeI_bound s w n l).trans
  apply (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos lp B)).mpr h)
    (by positivity : 0 ≤ 6*(N:ℝ)*(4*log N)^4)).trans
  exact le_of_eq (by unfold gain;ring)

theorem harmonic_prime_finiteness {s : Predicates} (b : moderate K w) (ma : pointwiseMajor w)
    (tail : lightTail w) (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  smoothed_suboctave_finiteness (excision_from_high b ma (typeI_from_harmonic s tail) sh) g

def highSlots (w : ℕ → ℕ → ℝ) (N : ℕ) :=
  (Icc 1 (2*N)).filter fun D => high w N D ≠ 0

def thinSupport (w : ℕ → ℕ → ℝ) (θ : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ((highSlots w N).card:ℝ) ≤ (2*(N:ℝ))^θ

theorem high_cost_bound (w : ℕ → ℕ → ℝ) (np : 1 ≤ N) {M : ℝ} (mp : 0 ≤ M)
    (p : ∀ D ∈ highSlots w N, |w N D| ≤ M) :
    highHarmonic w N ≤ ((highSlots w N).card:ℝ)*M/ceilingD N := by
  have cp : 0 < ceilingD N := by unfold ceilingD;positivity
  have eq : highHarmonic w N = ∑ D ∈ highSlots w N, |high w N D|/D := by
    unfold highHarmonic highSlots
    rw [sum_filter]
    apply sum_congr rfl
    intro D _
    by_cases z : high w N D = 0 <;> simp [z]
  rw [eq]
  calc
    _ ≤ ∑ _D ∈ highSlots w N, M/ceilingD N := by
      apply sum_le_sum
      intro D hd
      have n := (mem_filter.mp hd).2
      have hh : ceilingD N < (D:ℝ) := by by_contra h; exact n (if_neg h)
      rw [high,if_pos hh]
      have g := p D hd
      gcongr
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]

theorem power_log_aux {a : ℝ} (p : 0 < a) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, log N ^ B ≤ (2*(N:ℝ))^a := by
  have bd := (isLittleO_log_rpow_rpow_atTop (B:ℝ) p).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually bd] with N h
  change ‖log N ^ (B:ℝ)‖ ≤ 1 * ‖(N:ℝ)^a‖ at h
  apply le_trans _ (rpow_le_rpow (Nat.cast_nonneg N) (by linarith [Nat.cast_nonneg (α:=ℝ) N]) p.le)
  simpa only [Real.norm_eq_abs,one_mul,rpow_natCast,abs_of_nonneg
    (pow_nonneg (log_natCast_nonneg N) B),abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) a)] using h

def controlled (w : ℕ → ℕ → ℝ) (K : ℕ) :=
  ∀ᶠ N : ℕ in atTop, divisorWeights (2*N) K (w N)

/-- Sparsity is only required above the sub-half cutoff. -/
theorem thin_high_harmonic {θ : ℝ} (lt : θ < 1/2-6/10000)
    (bd : controlled w K) (th : thinSupport w θ) : lightTail w := by
  intro B
  let a := (1/2-6/10000-θ)/2
  have ap : 0 < a := by unfold a; linarith
  let u := a/((K:ℝ)+1)
  have up : 0 < u := by unfold u;positivity
  obtain ⟨n,h⟩ := eventually_atTop.mp (Erdos287.Scheme15Pool.divisor_bound up)
  filter_upwards [bd,th,power_log_aux ap B,eventually_ge_atTop n,eventually_ge_atTop 1]
    with N b t l nn np
  have x : (1:ℝ) ≤ 2*N := by exact_mod_cast (by omega : 1 ≤ 2*N)
  have xp := zero_lt_one.trans_le x
  have price (D : ℕ) (hd : D ∈ highSlots w N) : |w N D| ≤ (2*(N:ℝ))^a := by
    have r := (mem_filter.mp hd).1
    have f := h (2*N) (by omega) D (mem_Icc.mp r).2
    rw [Nat.cast_mul,Nat.cast_ofNat] at f
    apply (b D r).trans
    apply (pow_le_pow_left₀ (by unfold tau;positivity : 0 ≤ tau D) f K).trans
    rw [←rpow_mul_natCast xp.le]
    apply rpow_le_rpow_of_exponent_le x
    have e : u*((K:ℝ)+1) = a := div_mul_cancel₀ _ (by positivity)
    linarith
  have g := high_cost_bound w np (by positivity) price
  have v : highHarmonic w N ≤ (2*(N:ℝ))^θ*(2*(N:ℝ))^a/ceilingD N :=
    g.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t (by positivity))
      (by unfold ceilingD; positivity))
  have c : 0 < ceilingD N := by unfold ceilingD;positivity
  apply (mul_le_mul v l (pow_nonneg (log_natCast_nonneg N) B) (by positivity)).trans_eq
  rw [div_mul_eq_mul_div, ←rpow_add xp, ←rpow_add xp,
    show θ+a+a = 1/2-6/10000 by unfold a;ring]
  exact div_self c.ne'

theorem sparse_high_finiteness {s : Predicates} {θ : ℝ} (lt : θ < 1/2-6/10000)
    (bd : controlled w K) (th : thinSupport w θ) (ma : pointwiseMajor w)
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply harmonic_prime_finiteness (K:=K) _ ma (thin_high_harmonic lt bd th) sh g
  filter_upwards [bd] with N b
  intro D hd
  exact b _ ((Icc_subset_Icc_right (show N ≤ 2*N by omega)) hd)

end
end Erdos287PrimeTheory.Scheme19Actual
