import Erdos287PrimeTheory.Scheme19ActualStrip
import Erdos287PrimeTheory.Scheme19ActualLevel

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

def cutU (N : ℕ) := ⌊(2*(N:ℝ))^(1/10000:ℝ)⌋₊
def far (N : ℕ) := (N:ℝ)^(4997/10000:ℝ)
def maxU (N : ℕ) := (N:ℝ)^(3/20000:ℝ)
def smallE (N : ℕ) := (N:ℝ)^(1/20000:ℝ)

structure Limits (N U B : ℕ) : Prop where
  pos : 2 ≤ N
  lg : 1 ≤ log N
  u : 1 ≤ U
  ul : (U:ℝ) ≤ maxU N
  fee : log N ^ B ≤ smallE N
  main : ∀ D t : ℕ, 1 ≤ D → D ≤ N → 1 ≤ t → t ≤ N → |mixedMain U D t| ≤ 1/log N^B

theorem uniform_mixed_main (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D t : ℕ, 1 ≤ D → D ≤ N → 1 ≤ t → t ≤ N →
      |mixedMain (cutU N) D t| ≤ 1/log N^B := by
  have z := movingCoprime_of_summatoryMobiusPolylog summatoryMobiusPolylog
    (show (0:ℝ)<1/20000 by norm_num) (by norm_num) B
  obtain ⟨n,b⟩ := eventually_atTop.mp z
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 2] with N nn np D t dp du tp tu
  have sq : N ≤ (2*N)^2 := (show N ≤ 2*N by omega).trans (Nat.le_self_pow (by decide) _)
  apply mixed_convex_bound (Y:=(2*N)^2) _ _ _ tp dp
    ((Nat.mul_le_mul du tu).trans (by rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega)))
  intro y hy
  have v := b _ (nn.trans sq) y hy
  have e : (((2*N)^2:ℕ):ℝ)^(1/20000:ℝ) = (2*(N:ℝ))^(1/10000:ℝ) := by
    push_cast
    rw [←rpow_natCast_mul (by positivity)]
    norm_num
  dsimp only at v
  rw [e] at v
  unfold cutU
  have lp : 0 < log N := log_pos (by exact_mod_cast np)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le
    (log_le_log (by positivity) (Nat.cast_le.mpr sq)) _) (abs_nonneg _)

theorem limits_eventual (B : ℕ) : ∀ᶠ N : ℕ in atTop, Limits N (cutU N) B := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have bd := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (show (0:ℝ)<1/20000 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop 2,(tendsto_log_atTop.comp t).eventually_ge_atTop 1,
    eventual_power_compare (C:=(2:ℝ)^(1/10000:ℝ)) (show (1:ℝ)/10000 < 3/20000 by norm_num),
    t.eventually bd,uniform_mixed_main B] with N np lg u f m
  change 1 ≤ log N at lg
  refine ⟨np,lg,?_,?_,?_,m⟩
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast (show 1 ≤ 2*N by omega)) (by norm_num)
  · apply (Nat.floor_le (by positivity : 0 ≤ (2*(N:ℝ))^(1/10000:ℝ))).trans
    rw [mul_rpow (by positivity) (by positivity)]
    exact u
  · change ‖log N ^ (B:ℝ)‖ ≤ 1 * ‖(N:ℝ)^(1/20000:ℝ)‖ at f
    simpa only [smallE,Real.norm_eq_abs,one_mul,rpow_natCast,abs_of_nonneg
      (pow_nonneg (by linarith : 0 ≤ log N) B),abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N)
        ((1:ℝ)/20000))] using f

variable {N U B t : ℕ}

theorem far_below (np : 1 ≤ N) (h : (t:ℝ) ≤ far N) : t ≤ N :=
  Nat.cast_le.mp (h.trans (below np (by norm_num)))

theorem Limits.small (l : Limits N U B) : U ≤ N :=
  Nat.cast_le.mp (l.ul.trans (below (by have := l.pos;omega) (by norm_num)))

theorem far_square (np : 1 ≤ N) (h : (t:ℝ) ≤ far N) : t*t ≤ N := by
  have x := mul_le_mul h h (by positivity) (by unfold far; positivity)
  unfold far at x
  rw [←Nat.cast_mul,←rpow_add (by positivity)] at x
  exact Nat.cast_le.mp (x.trans (below np (by norm_num)))

theorem Limits.product_cap (l : Limits N U B) (h : (t:ℝ) ≤ far N) :
    t*U < N := by
  have p : 1 < (N:ℝ) := by exact_mod_cast l.pos
  have m := mul_le_mul h l.ul (by positivity) (by unfold far;positivity)
  unfold maxU far at m
  rw [←Nat.cast_mul,←rpow_add (by positivity)] at m
  exact Nat.cast_lt.mp (m.trans_lt ((rpow_lt_rpow_of_exponent_lt p
    (by norm_num : (4997:ℝ)/10000 + 3/20000 < 1)).trans_eq (rpow_one _)))

theorem Limits.cover (l : Limits N U B) {a e : ℕ} (tp : 0 < t) (h : (t:ℝ) ≤ far N)
    (ep : 0 < e) (eu : (e:ℝ) ≤ smallE N) (ap : 0 < a) (au : a ≤ U) :
    t*e*a ∈ rangeBV N := by
  have np := l.pos
  apply mem_Icc.mpr
  refine ⟨Nat.mul_pos (Nat.mul_pos tp ep) ap,Nat.le_floor ?_⟩
  push_cast
  apply (mul_le_mul (mul_le_mul h eu (by positivity) (by unfold far;positivity))
    ((Nat.cast_le.mpr au).trans l.ul) (by positivity) (by unfold far smallE;positivity)).trans
  unfold far smallE maxU
  rw [←rpow_add (by positivity),←rpow_add (by positivity)]
  norm_num

end
end Erdos287PrimeTheory.Scheme19Actual
