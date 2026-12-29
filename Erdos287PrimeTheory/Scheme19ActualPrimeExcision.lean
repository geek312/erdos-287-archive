import Erdos287PrimeTheory.Scheme19ActualCancellation

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287 Erdos287PrimeTheory.Chen

variable {K : ℕ} {w : ℕ → ℕ → ℝ} {s : Predicates}

def pointwiseMajor (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ q ∈ band N, sieve (w N) (companion q) ≤ upper N (companion q)

def belowHalf (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ D ∈ Icc 1 (2*N), w N D ≠ 0 → (D:ℝ) ≤ ceilingD N

theorem actual_typeI (s : Predicates) (b : moderate K w) (support : belowHalf w) :
    negligible (term (actualCut s) w typeI) := by
  apply typeI_from_high s b
  intro B c cp
  filter_upwards [support] with N u
  have z : term (actualCut s) (high w) typeI N = 0 := by
    apply sum_eq_zero
    intro q hq
    have mp : 0 < companion q := by have := (mem_filter.mp hq).2.pos; unfold companion; omega
    apply sum_eq_zero
    intro D hd
    have dvd := (Nat.mem_divisors.mp hd).1
    have hb := u D (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd mp,
      (Nat.le_of_dvd mp dvd).trans (companion_range hq).2.le⟩)
    have high0 : high w N D = 0 := by
      unfold high; split
      next l => exact Classical.byContradiction fun h => l.not_ge (hb h)
      rfl
    simp [high0]
  rw [z,abs_zero,zero_mul]
  positivity

theorem excision_from_high (b : moderate K w) (ma : pointwiseMajor w)
    (big : negligible (term (actualCut s) (high w) typeI))
    (sh : negligible (term (actualCut s) w shells)) :
    Excision (actualCut s) w :=
  ⟨ma,typeI_from_high s b big,actual_small_product s b,actual_tail_negligible s w,sh⟩

theorem actual_three_excision (b : moderate K w) (ma : pointwiseMajor w)
    (sup : belowHalf w) (sh : negligible (term (actualCut s) w shells)) :
    Excision (actualCut s) w :=
  ⟨ma,actual_typeI s b sup,actual_small_product s b,actual_tail_negligible s w,sh⟩

theorem actual_prime_finiteness (b : moderate K w) (ma : pointwiseMajor w)
    (sup : belowHalf w) (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (gap (actualCut s) w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  smoothed_suboctave_finiteness (actual_three_excision b ma sup sh) g

/-- No upper restriction on D. The unestimated high part of Type I is
kept explicitly in the residual instead of being dropped. -/
def adjustedGap (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) :=
  gap (actualCut s) w N - term (actualCut s) (high w) typeI N

theorem adjusted_upper (b : moderate K w) (ma : pointwiseMajor w)
    (sh : negligible (term (actualCut s) w shells)) (B : ℕ) {c : ℝ} (cp : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (primePairSet N).card = 0 → adjustedGap s w N * log N ^ B ≤ c*N := by
  have a : 0<c/5 := by positivity
  filter_upwards [ma,actual_low_typeI s b B _ a,actual_small_product s b B _ a,
    sh B _ a,ninth_negligible B _ a,eventually_ge_atTop (2:ℕ)] with N m i v r e n
  intro zero
  have z : 0 ≤ log N ^ B :=
    pow_nonneg (log_nonneg (by exact_mod_cast (show 1≤N by omega))) _
  have cleanle (f : ℝ) (p : |f| * log N ^ B ≤ c/5*N) : f * log N ^ B ≤ c/5*N :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) z).trans p
  have h := chen_mobius_master N (by omega) _ m
  rw [zero,Nat.cast_zero,exact_dyadic_partition (actualCut s) w N,typeI_split,
    actual_tail_zero] at h
  unfold adjustedGap gap
  linarith only [mul_le_mul_of_nonneg_right h z, cleanle _ i, cleanle _ v, cleanle _ r,
    cleanle _ e, mul_pos cp (show (0:ℝ) < N by positivity)]

theorem adjusted_prime_finiteness (b : moderate K w) (ma : pointwiseMajor w)
    (sh : negligible (term (actualCut s) w shells))
    (g : SmoothGain (adjustedGap s w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply exceptional_finite_of_suboctave
  obtain ⟨B,c,cp,big⟩ := smooth_extract g
  obtain ⟨y,hy⟩ := eventually_atTop.mp (adjusted_upper b ma sh B cp)
  filter_upwards [big,eventually_ge_atTop y] with X H hx
  obtain ⟨N,a,b,r⟩ := H
  exact ⟨N,a,b,Nat.pos_of_ne_zero fun z => r.not_ge (hy N (hx.trans a) z)⟩

end
end Erdos287PrimeTheory.Scheme19Actual
