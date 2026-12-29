import Divisors287.Consequences

namespace Erdos287.Denominator
open Finset Filter
noncomputable section
set_option maxHeartbeats 1300000

theorem slow {a : ℕ} (ha : 0 < a) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, loss M ^ a ≤ c * (M:ℝ)^ε := by
  have h := (isLittleO_log_rpow_atTop (div_pos he (Nat.cast_pos.mpr ha))).pow ha
  have hh := h.bound (by positivity : 0 < c / 2^a)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
    with M hM hg
  have hw : (0:ℝ) < M := (Real.exp_pos 1).trans_le hg
  have hl := (Real.le_log_iff_exp_le hw).mpr hg
  have hlog : 0 ≤ Real.log M := by linarith
  change ‖Real.log M ^ a‖ ≤ c / 2^a * ‖((M:ℝ)^(ε/(a:ℝ)))^a‖ at hM
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul_natCast hw.le,div_mul_cancel₀ _ (by positivity : (a:ℝ) ≠ 0)] at hM
  calc
    _ ≤ (2 * Real.log M) ^ a := pow_le_pow_left₀ (by unfold loss; linarith)
      (by unfold loss; linarith) _
    _ ≤ 2^a * (c/2^a * (M:ℝ)^ε) := by rw [mul_pow]; gcongr
    _ = _ := by field_simp

theorem growth {N D k : ℕ} {c : ℝ} (hk : 0 < k) (hc : 0 < c) (h : supply N D k c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, dense S M →
      (M:ℝ)^(1-ε) ≤ (large D M S).card ∧ (M:ℝ)^(1-ε) ≤ Real.log (mass S).den := by
  have ha : 0 < order k := by unfold order; positivity
  filter_upwards [slow ha he (by positivity : 0 < c/4),eventually_ge_atTop N,
    eventually_ge_atTop 100000] with M e hn hm
  intro S hs
  obtain ⟨_,a,b⟩ := force h hn hm hs
  have hm' : (100000:ℝ) ≤ M := by exact_mod_cast hm
  have mp : (0:ℝ) < M := by linarith
  have hl : 1 ≤ Real.log M := (Real.le_log_iff_exp_le mp).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hd : 0 ≤ Real.log (mass S).den :=
    Real.log_nonneg (by exact_mod_cast (mass S).den_pos)
  rw [Real.rpow_sub mp, Real.rpow_one]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hc
    have u := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2 * ((large D M S).card:ℝ))
    linarith only [a,u, mul_pos hc mp]
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hc
    have u := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 4 * Real.log (mass S).den)
    linarith only [b,u,le_mul_of_one_le_right (mul_pos hc mp).le hl]

end
end Erdos287.Denominator
