import Erdos287.Scheme17PruneMesh

/-! A logarithmic mesh absorbing the losses from prime powers and the boundary strip. -/
namespace Erdos287.Scheme17Prune
open Real Filter
noncomputable section
set_option maxHeartbeats 500000

def roughCut (X : ℕ) := ⌊Real.exp ((Real.log X)^(1/4:ℝ))⌋₊

def meshCut (X j : ℕ) := ⌈(Real.log X)^j⌉₊

theorem roughCut_le_sqrt {X : ℕ} (hx : 0 < (X:ℝ)) (hl : 4 ≤ log X) :
    (roughCut X:ℝ) ≤ √(X:ℝ) := by
  have h := rpow_le_rpow_of_exponent_le (show 1 ≤ log X by linarith)
    (by norm_num : (1/4:ℝ) ≤ 1/2)
  have s : √(log X) ≤ log X * (1/2:ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  rw [roughCut,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
  refine (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr ?_)
  exact h.trans (by rwa [← Real.sqrt_eq_rpow])

theorem mesh_cost (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ meshCut X j ∧
      (↑(roughCut X * X.log2 + 256*(X / meshCut X j)+257):ℝ) * (log X)^j ≤ 514*X := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have fee := (isLittleO_log_rpow_rpow_atTop (↑(j+1:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).bound lp
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),(tendsto_log_atTop.comp t).eventually_ge_atTop 4,
    t.eventually fee] with X big hl cost
  change 4 ≤ log X at hl
  have xp : 0 < X := by omega
  have xr : 0 < (X:ℝ) := by positivity
  have lg : 1 ≤ log X := by linarith
  have lpos := zero_lt_one.trans_le lg
  have ce : log X ^ j ≤ (meshCut X j:ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp ((one_le_pow₀ lg).trans ce),?_⟩
  have price : log X ^ (j+1) ≤ log 2 * √(X:ℝ) := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos lpos (j+1)),
      ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] using cost
  have s : (X.log2:ℝ) * (log X)^j ≤ √(X:ℝ) := by
    have dyad : (2:ℝ)^X.log2 ≤ X := by
      exact_mod_cast (Nat.le_log2 xp.ne').mp le_rfl
    have h := log_le_log (by positivity) dyad
    rw [Real.log_pow] at h
    apply le_of_mul_le_mul_right _ lp
    rw [pow_succ] at price
    linarith only [mul_le_mul_of_nonneg_right h (pow_pos lpos j).le,price]
  have r : (roughCut X:ℝ)*X.log2*(log X)^j ≤ X := by
    rw [mul_assoc]
    exact (mul_le_mul (roughCut_le_sqrt xr hl) s (by positivity)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt xr.le)
  have mx : ((X / meshCut X j : ℕ):ℝ) * log X^j ≤ X := by
    exact (mul_le_mul_of_nonneg_left ce (Nat.cast_nonneg _)).trans
      (by exact_mod_cast Nat.div_mul_le_self X (meshCut X j))
  have one : 1 ≤ (X.log2:ℝ) := by
    exact_mod_cast (Nat.le_log2 xp.ne').mpr (by simpa using big : 2^1 ≤ X)
  have v : log X^j ≤ X := by
    have xx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    exact ((le_mul_of_one_le_left (pow_pos lpos j).le one).trans s).trans
      (Real.sqrt_le_iff.mpr ⟨xr.le,by nlinarith⟩)
  push_cast
  linarith only [r,mx,v]

theorem budget (a D : ℕ) (C : ℝ) (c : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, 1 ≤ meshCut X j ∧
      (((roughCut X * X.log2 + 256*(X / meshCut X j)+257 : ℕ):ℝ) * (Real.log X)^2 *
        (C*X*(1+Real.log X)^D)) * ((Real.log X)^a)^2 ≤ (X:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop (2+D+a*2+1)] with j hj
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [mesh_cost j,t.eventually_ge_atTop 1,t.eventually_ge_atTop (514*C*2^D)]
    with X data hl fee
  change 1 ≤ log X at hl
  change 514*C*2^D ≤ log X at fee
  have lp := zero_lt_one.trans_le hl
  let R : ℝ := ↑(roughCut X * X.log2 + 256*(X / meshCut X j)+257)
  have nn : 0 ≤ R := by unfold R; positivity
  refine ⟨data.1,?_⟩
  apply le_of_mul_le_mul_right _ lp
  calc
    _ ≤ R * log X^2 * (C*X*((2:ℝ)*log X)^D) * (log X^a)^2 * log X := by
      have h : 1+log X ≤ 2*log X := by linarith
      unfold R
      gcongr
    _ = R * log X^(2+D+a*2+1) * (C*2^D*X) := by
      rw [pow_succ (log X) (2+D+a*2),pow_add (log X) (2+D),pow_add (log X) 2,pow_mul,mul_pow]
      ring
    _ ≤ R * log X^j * (C*2^D*X) := by gcongr
    _ ≤ 514*X*(C*2^D*X) := mul_le_mul_of_nonneg_right data.2 (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right fee (sq_nonneg (X:ℝ))]

end
end Erdos287.Scheme17Prune
