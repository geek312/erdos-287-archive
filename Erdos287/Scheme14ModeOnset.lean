import Erdos287.Scheme14ExactCompletion

/-! Uniform numerical conditions for Fourier completion with an lcm denominator. -/
namespace Erdos287.Scheme14Completion
open Real Filter Finset Scheme14Fourier
noncomputable section

variable {c c₁ C σ : ℝ}

/-- The linear bound saves one logarithm compared with the factorial estimate. -/
theorem log_lcm_bound (Y : ℕ) : log (Nat.lcmUpto Y) ≤ 7 * (Y:ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg Y)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (Nat.cast_nonneg _)

/-- The smoothness exponent may be anywhere strictly below the separation exponent. -/
theorem mode_onset_of_lt (hc : 0 < c) (h₁ : 0 < c₁) (_hC : 0 < C)
    (hσ : σ < 11/60) :
    ∀ᶠ M : ℝ in atTop, ∀ (Y : ℕ) (ρ : ℝ),
      (Y:ℝ) ≤ M^σ → c₁ / log M ≤ ρ → ρ ≤ C / log M →
      0 < M ∧ 4*π ≤ M^((1:ℝ)/3) ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ*(4*π)^3 ≤ 1 ∧
        log (Nat.lcmUpto Y) < 8*ρ*(1-ρ)*(c*M^((11:ℝ)/60)) := by
  have o := (isLittleO_log_rpow_atTop (sub_pos.mpr hσ)).def
    (show 0 < c*c₁/2 by positivity)
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop (4*π),
    tendsto_log_atTop.eventually_ge_atTop (2*C),
    tendsto_log_atTop.eventually_ge_atTop (C*(4*π)^3),o]
    with M hm large hhalf hrare hpow Y ρ hy hlo hup
  have p := zero_lt_one.trans hm
  have l := log_pos hm
  have rp : 0 < ρ := (div_pos h₁ l).trans_le hlo
  have half : ρ ≤ 1/2 := hup.trans ((div_le_iff₀ l).mpr (by linarith only [hhalf]))
  refine ⟨p,large,rp.le,by linarith only [half],?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hup (by positivity : 0 ≤ (4*π)^3)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ l,one_mul]
    exact hrare
  simp only [Real.norm_eq_abs,abs_of_pos l,abs_of_nonneg (Real.rpow_nonneg p.le _)] at hpow
  have hh : c₁ ≤ ρ*log M := (div_le_iff₀ l).mp hlo
  have hq : c₁/2 ≤ (1-ρ)*(ρ*log M) := by
    have b := mul_le_mul (show 1/2 ≤ 1-ρ by linarith only [half]) hh h₁.le
      (show 0 ≤ 1-ρ by linarith only [half])
    linarith only [b]
  apply lt_of_mul_lt_mul_right _ l.le
  calc
    log (Nat.lcmUpto Y) * log M
      ≤ (7*M^σ)*(c*c₁/2*M^(11/60-σ)) :=
        mul_le_mul ((log_lcm_bound Y).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
          hpow l.le (by positivity)
    _ = 7/2 * c₁ * (c*M^((11:ℝ)/60)) := by
      rw [show M^((11:ℝ)/60) = M^σ * M^(11/60-σ) by
        rw [← Real.rpow_add p]; ring_nf]
      ring
    _ < 8*ρ*(1-ρ)*(c*M^((11:ℝ)/60)) * log M := by
      have a := mul_le_mul_of_nonneg_right hq (show 0 ≤ c*M^((11:ℝ)/60) by positivity)
      have z : 0 < c₁ * (c*M^((11:ℝ)/60)) := by positivity
      linarith only [a,z]

theorem mode_onset (hc : 0 < c) (h₁ : 0 < c₁) (hC : 0 < C) :
    ∀ᶠ M : ℝ in atTop, ∀ (Y : ℕ) (ρ : ℝ),
      (Y:ℝ) ≤ M^((1:ℝ)/10) → c₁ / log M ≤ ρ → ρ ≤ C / log M →
      0 < M ∧ 4*π ≤ M^((1:ℝ)/3) ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ*(4*π)^3 ≤ 1 ∧
        log (Nat.lcmUpto Y) < 8*ρ*(1-ρ)*(c*M^((11:ℝ)/60)) :=
  mode_onset_of_lt hc h₁ hC (by norm_num)


/-- After the numerical onset the pool, grid, mean and separation hypotheses suffice. -/
theorem eventual_exact_completion (hc : 0 < c) (h₁ : 0 < c₁) (hC : 0 < C)
    (hσ : σ < 11/60) :
    ∀ᶠ M : ℝ in atTop, ∀ (Y : ℕ) (ρ : ℝ) (U : Finset ℕ) (ξ : ℚ),
      (Y:ℝ) ≤ M^σ → c₁ / log M ≤ ρ → ρ ≤ C / log M →
      (U.card:ℝ) ≤ M → (∀ n ∈ U, M/2 ≤ n) →
      (∀ n ∈ U, n ∣ Nat.lcmUpto Y) → (∑ n ∈ U, (1:ℚ)/n) < 1 →
      0 ≤ ξ → ξ < 1 → (∃ k : ℤ, (Nat.lcmUpto Y:ℚ)*ξ = k) →
      (ξ:ℝ) = ρ * ∑ n ∈ U, (1:ℝ)/n →
      (∀ h : ℤ, -(Nat.lcmUpto Y:ℤ) < 2*h → 2*h ≤ (Nat.lcmUpto Y:ℤ) →
        M^((2:ℝ)/3) < |(h:ℝ)| →
        c*M^((11:ℝ)/60) ≤ ∑ n ∈ U, |(h:ℝ)/n - round ((h:ℝ)/n)|^2) →
      0 < prob U ρ ξ ∧ ∃ T ⊆ U, ∑ n ∈ T, (1:ℚ)/n = ξ := by
  filter_upwards [mode_onset_of_lt hc h₁ hC hσ]
    with M ok Y ρ U ξ hy hr hs size low hd mass lo hi grid mean sep
  obtain ⟨mp,large,hp,hu,rare,tail⟩ := ok Y ρ hy hr hs
  let _ : NeZero (Nat.lcmUpto Y) := ⟨Nat.lcmUpto_ne_zero Y⟩
  exact exact_completion_of_fourier_separation mp large hp hu rare size low hd mass
    lo hi grid mean hc sep tail

end
end Erdos287.Scheme14Completion
