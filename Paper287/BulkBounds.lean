import Paper287.Isolation
import Paper287.TiltLimit
import Paper287.Variance

/-! Quantitative checks at the cutoffs, and nonemptiness before taking logs. -/

namespace Paper287.BulkBounds

open Finset Filter Topology Real Paper287.Transfer Paper287.Rounded Paper287.Pressure

theorem cutoffs :
    ∀ᶠ M : ℕ in atTop, 0 < paperY M ∧ paperY M ≤ paperX M ∧
      paperY M ^ 2 ≤ M ∧ M ^ 2 ≤ oddLcm (paperY M) := by
  have tx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [paperY_bounds, eventually_ge_atTop 2,
    tx.eventually (eventually_ge_atTop (Nat.factorial 13 : ℝ))] with M hb hm hl
  change (Nat.factorial 13 : ℝ) ≤ log M at hl
  have hm' : 0 < (M : ℝ) := by positivity
  have hx : 0 < log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hs : log M ^ 12 ≤ M := by
    have h := Real.pow_div_factorial_le_exp (log M) hx.le 13
    rw [Real.exp_log hm'] at h
    apply le_of_mul_le_mul_right _ hx
    calc
      _ = log M ^ 13 := by ring
      _ ≤ (M : ℝ) * (Nat.factorial 13 : ℝ) :=
        (div_le_iff₀ (by positivity)).mp h
      _ ≤ M * log M := mul_le_mul_of_nonneg_left hl hm'.le
  have hy : 0 < paperY M := by
    by_contra! h
    have hz : paperY M = 0 := by omega
    have hc := hb.2
    rw [hz] at hc
    have h0 : oddLcm 0 = 1 := by simp [oddLcm]
    rw [h0] at hc
    nlinarith
  refine ⟨hy,?_,hb⟩
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  have hy' : (paperY M : ℝ)^2 ≤ M := by exact_mod_cast hb.1
  have sq : ((paperY M : ℝ) * log M ^ 6)^2 ≤ (M : ℝ)^2 := by
    rw [mul_pow, ← pow_mul, sq (M : ℝ)]
    exact mul_le_mul hy' hs (by positivity) hm'.le
  nlinarith

theorem grid_width (H : ℕ → ℚ) (shrink : Tendsto (fun M => (H M : ℝ)) atTop (𝓝 0))
    (wide : Tendsto (fun M : ℕ => (M : ℝ) * (H M : ℝ)^2) atTop atTop)
    (pos : ∀ᶠ M in atTop, 0 ≤ H M) :
    ∀ᶠ M : ℕ in atTop, 0 < H M ∧ H M < 1 ∧ (M : ℚ) / oddLcm (paperY M) ≤ H M/80 := by
  filter_upwards [shrink.eventually (gt_mem_nhds zero_lt_one),
    wide.eventually (eventually_ge_atTop 80), pos, cutoffs, eventually_gt_atTop 0]
    with M hu hl hp hc hm
  change (H M : ℝ) < 1 at hu
  change 80 ≤ (M : ℝ) * (H M : ℝ)^2 at hl
  have h0 : 0 ≤ (H M : ℝ) := by exact_mod_cast hp
  have hm' : 0 < (M : ℝ) := by positivity
  have h1 : 80 ≤ (M : ℝ) * H M := hl.trans (mul_le_mul_of_nonneg_left (by nlinarith) hm'.le)
  have h2 : 0 < H M := by
    by_contra! h
    have hh : (H M : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  refine ⟨h2,by exact_mod_cast hu,?_⟩
  have he : (80 : ℚ) ≤ M * H M := by exact_mod_cast h1
  have hq : (M : ℚ)^2 ≤ oddLcm (paperY M) := by exact_mod_cast hc.2.2.2
  have hqp : 0 < (oddLcm (paperY M) : ℚ) := Nat.cast_pos.mpr (oddLcm_valid _).1
  rw [div_le_div_iff₀ hqp (by norm_num)]
  calc
    _ ≤ (M : ℚ) * (M * H M) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = H M * (M : ℚ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq h2.le

/-- A positive typical mass forces a genuine weighted solution, including
when the logarithm convention at zero could conceal an empty family. -/
theorem nonempty {L M X Y : ℕ} {S T B : Finset ℕ} {b δ : ℝ}
    (a : Bulk L M X Y S T B b δ) : (weighted L M X Y B).Nonempty := by
  have ht : (typical S M b δ).Nonempty := by
    by_contra h
    have hb := typical_weight a.positive a.concentration
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hb
    exact (not_lt_of_ge hb) (half_pos (partition_pos _ _ _))
  exact card_pos.mp ((card_pos.mpr ht).trans_le
    (card_weighted_lower a.span a.free a.reserve a.sep a.fill))

end Paper287.BulkBounds
