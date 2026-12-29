import Erdos287.Scheme15BandGrowth

/-! Uniform threshold estimates for a polynomial in the logarithm. The second cutoff below is used to prove natural density. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

def B (M a : ℕ) :=
  (Icc a M).filter (fun n => ¬ n ∣ Nat.lcmUpto ⌊(M:ℝ)/(2*F₀ M)⌋₊)

def Bad (M a : ℕ) (Y : ℝ) :=
  (Icc a M).filter (fun n => ¬ n ∣ Nat.lcmUpto ⌊Y⌋₊)

structure Window (M : ℕ) (T : ℝ) : Prop where
  mp : 1 < (M:ℝ)
  xl : 1 ≤ log M
  tl : 1 ≤ T
  sm : (log T)^2 ≤ log M
  small : 2*log T ≤ log M
  sq : √(M:ℝ) ≤ (M:ℝ)/T
  loss : log M ≤ √((M:ℝ)/T)

theorem big :
    ∀ᶠ M : ℕ in atTop, ∀ T : ℝ, 1 ≤ T → T ≤ (log M)^4 → Window M T := by
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have xt := tendsto_log_atTop.comp mt
  filter_upwards [mt.eventually_gt_atTop 1,
    xt.eventually_ge_atTop 4,
    xt.eventually (log_powers_small 2 16 1 (by norm_num) (by norm_num)),
    mt.eventually (log_powers_small 8 1 1 (by norm_num) (by norm_num))]
      with M hM h g e T l u
  change 4 ≤ log M at h
  change 16 * log (log M)^2 ≤ (log M)^((1:ℝ)) at g
  rw [Real.rpow_one] at g
  rw [Real.rpow_one,one_mul] at e
  have xp : 1 ≤ log M := by linarith
  have tp := zero_lt_one.trans_le l
  have mp := zero_lt_one.trans hM
  have ts : (log T)^2 ≤ log M := by
    have z := log_le_log tp u
    rw [log_pow,Nat.cast_ofNat] at z
    nlinarith only [g,pow_le_pow_left₀ (log_nonneg l) z 2]
  have sq : √(M:ℝ) ≤ (M:ℝ)/T := by
    have z : T ≤ √(M:ℝ) := u.trans (le_sqrt_of_sq_le (by rw [← pow_mul];exact e))
    rw [le_div_iff₀ tp]
    exact (mul_le_mul_of_nonneg_left z (sqrt_nonneg _)).trans_eq (mul_self_sqrt mp.le)
  refine ⟨hM,xp,l,ts,by nlinarith only [ts,h,sq_nonneg (log T-2)],sq,?_⟩
  apply le_sqrt_of_sq_le
  refine le_trans ?_ sq
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact (pow_le_pow_right₀ xp (by decide)).trans e

theorem scale :
    ∀ᶠ M : ℕ in atTop, 1 ≤ 2*F₀ M ∧ 2*F₀ M ≤ (log M)^3 := by
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [mt.eventually growth.2.2.2,
    (Real.tendsto_log_atTop.comp mt).eventually_ge_atTop 4] with M h hp
  change 4 ≤ log M at hp
  have ub := h.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log M)
    (show (11:ℝ)/10 ≤ ((2:ℕ):ℝ) by norm_num))
  rw [rpow_natCast] at ub
  constructor
  · linarith only [h.1,hp]
  · nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (log M)),ub,sq_nonneg (log M)]

theorem typical :
    ∀ᶠ M : ℕ in atTop, Window M (2*F₀ M) := by
  filter_upwards [big,scale,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with M b h p
  exact b _ h.1 (h.2.trans (pow_le_pow_right₀ p (by decide)))

end
end Erdos287.Scheme16Census
