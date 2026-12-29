import Erdos287.Scheme16CensusDefs
import Erdos287.Scheme16Variable
import Erdos287.Scheme13ExactEntropy

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme13EntropyTheta Scheme15Band Scheme16Census
noncomputable section
set_option maxHeartbeats 1600000


def unit (M : ℕ) := 1 / log M
def rate (M : ℕ) := log (2*F₀ M) * unit M
def shift (M : ℕ) := rate M + 1000*unit M
def start (M : ℕ) := ⌊exp (-1)*(1-shift M)*M⌋₊

theorem exp_bounds : 1/3 < exp (-1) ∧ exp (-1) ≤ 3/8 := by
  rw [exp_neg,lt_inv_comm₀ (by norm_num) (exp_pos _),
    inv_le_comm₀ (exp_pos _) (by norm_num)]
  constructor <;> linarith [exp_one_gt_d9,exp_one_lt_d9]

structure Scale (M : ℕ) : Prop where
  bs : Base M
  win : Window M (2*F₀ M)
  big : 100 ≤ unit M * M
  r : 0 ≤ rate M
  sm : shift M ^ 2 ≤ unit M
  k : 100*shift M ≤ κ M
  lt : 2*F₀ M ≤ Scheme15Neighbor.limit M

variable {M : ℕ}

theorem scales : ∀ᶠ M : ℕ in atTop, Scale M := by
  filter_upwards [base,typical,scale,mt.eventually (powers 1 100),xt.eventually_ge_atTop 10000,
    yt.eventually_ge_atTop 1000,xt.eventually (powers 2 160000)] with M b win bd l q y0 u
  change 10000 ≤ log M at q
  change 1000 ≤ log (log M) at y0
  change 160000 * log (log M)^2 ≤ log M at u
  change 100 * log M ^ 1 ≤ (M:ℝ) at l
  rw [pow_one] at l
  have xp : 0 < log M := by linarith
  have top := log_le_log (zero_lt_one.trans_le bd.1) bd.2
  rw [log_pow] at top
  push_cast at top
  have btm := log_nonneg bd.1
  have sq : (100*(log (2*F₀ M)+1000))^2 ≤ log M := by
    nlinarith only [u,pow_le_pow_left₀ (by linarith : 0≤100*(log (2*F₀ M)+1000))
      (show 100*(log (2*F₀ M)+1000) ≤ 400*log (log M) by linarith only [top,y0]) 2]
  have z : (100*shift M)^2 ≤ unit M := by
    rw [shift,rate,← add_mul,← mul_assoc,unit,← mul_div_assoc,mul_one,div_pow]
    field_simp
    linarith
  have m : 100*shift M ≤ √(unit M) := Real.le_sqrt_of_sq_le z
  have kk : √(unit M) ≤ κ M := by
    rw [unit,Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_eq_rpow,κ]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le win.xl (by norm_num))
  refine ⟨b,win,?_,mul_nonneg btm (by unfold unit; positivity),?_,m.trans kk,?_⟩
  · rw [unit,one_div,le_inv_mul_iff₀ xp];linarith
  · nlinarith only [z,sq_nonneg (shift M)]
  · rw [Scheme15Neighbor.limit,← log_le_iff_le_exp (zero_lt_one.trans_le bd.1)]
    refine le_trans (Real.le_sqrt_of_sq_le win.sm) ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le win.xl (by norm_num)

theorem Scale.up (s : Scale M) : 0 < unit M :=
  one_div_pos.mpr (zero_lt_one.trans_le s.win.xl)

theorem Scale.point (s : Scale M) :
    left M ≤ start M ∧ 2 * start M + 4 ≤ M ∧
    exp (-1)*(1-shift M)*M < (start M:ℝ)+1 ∧
    (start M:ℝ) ≤ exp (-1)*(1-shift M)*M := by
  have d := s.k
  have p := s.up
  have r := s.r
  have ns : 0 ≤ shift M := by unfold shift;positivity
  have su : shift M ≤ 1/100 := by linarith only [d,s.bs.2.2.1]
  obtain ⟨lo,hi⟩ := exp_bounds
  have u : (start M:ℝ) ≤ exp (-1)*(1-shift M)*M :=
    Nat.floor_le (by
      have : 0 < 1-shift M := by linarith
      positivity)
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)),?_,
    Nat.lt_floor_add_one _,u⟩
  · rw [← exp_neg];nlinarith only [d,ns,mul_le_mul_of_nonneg_right hi ns]
  · have b : (100:ℝ) ≤ M := by exact_mod_cast s.bs.1
    have t : exp (-1)*(1-shift M) ≤ 3/8 := by nlinarith
    have lt : 2*(start M:ℝ)+4 ≤ M := by
      linarith only [u,b,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg M)]
    exact_mod_cast lt

end
end Erdos287.Scheme16
