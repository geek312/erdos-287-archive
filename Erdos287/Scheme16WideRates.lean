import Erdos287.Scheme15ExactCompletionTheorem

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme14Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1600000

variable {M n C B : ℕ} {F S A₀ A₁ P : Finset ℕ}

theorem digit_loss (B : ℕ) :
    ∀ᶠ M : ℕ in atTop, 4*((∑ _ ∈ Ioc (cut M) (Nat.sqrt M), B : ℕ):ℝ) ≤ 1/log M*M := by
  have o := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).def
    (show 0 < 1/(4*((B:ℝ)+1)) by positivity)
  filter_upwards [base,tendsto_natCast_atTop_atTop.eventually o] with M b v
  have m : (100:ℝ) ≤ M := by exact_mod_cast b.1
  have mp : 0 < (M:ℝ) := by linarith
  have l := log_pos (show (1:ℝ) < M by linarith)
  simp only [Real.norm_eq_abs,abs_of_pos l,← Real.sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] at v
  have u : 4*(B:ℝ)*log M ≤ √(M:ℝ) := by
    rw [one_div,le_inv_mul_iff₀ (by positivity)] at v
    linarith
  have h : ((∑ _ ∈ Ioc (cut M) (Nat.sqrt M), B : ℕ):ℝ) ≤ √(M:ℝ)*B := by
    simp only [sum_const,smul_eq_mul,Nat.card_Ioc,Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans (Nat.sqrt_le' M)
  rw [one_div,le_inv_mul_iff₀ l]
  nlinarith only [mul_le_mul_of_nonneg_left h l.le,
    mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg M),Real.sq_sqrt mp.le]

def WideRates (M C : ℕ) : Prop :=
  4*π ≤ (M:ℝ)^((1:ℝ)/3) ∧
  ∀ (P : Finset ℕ) (ξ : ℚ), 1/(C:ℝ) ≤ (mass P:ℝ) → mass P < 1 →
    1/log M ≤ (ξ:ℝ) → (ξ:ℝ) ≤ 8*κ M →
    0 ≤ ξ ∧ ξ < 1 ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ*(4*π)^3 ≤ 1 ∧
      (ξ:ℝ) = ρ * ∑ n ∈ P, (1:ℝ)/n ∧
      log (Nat.lcmUpto (cut M)) < 8*ρ*(1-ρ)*(1*(M:ℝ)^((11:ℝ)/60))

theorem wide_rates (cp : 0 < C) : ∀ᶠ M : ℕ in atTop, WideRates M C := by
  have lim : Tendsto (fun M => 8*κ M*C) atTop (nhds 0) := by
    simpa using (κ_zero.const_mul (8:ℝ)).mul_const (C:ℝ)
  have on := mode_onset (c:=1) (c₁:=1) (C:=1) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [base,tendsto_natCast_atTop_atTop.eventually on,
    lim.eventually_le_const (show (0:ℝ)<1/2 by norm_num),
    lim.eventually_le_const (show (0:ℝ)<1/(4*π)^3 by positivity)] with M b v small rare
  obtain ⟨_,large,hp,_,_,tail⟩ := v (cut M) (1/log M) (Nat.floor_le (by positivity)) le_rfl le_rfl
  refine ⟨large,?_⟩
  intro P ξ pl ph xl xh
  have pos := (one_div_pos.mpr (log_pos (show (1:ℝ) < M by exact_mod_cast (show 1 < M by have := b.1; omega)))).trans_le xl
  have top : (ξ:ℝ) < 1 := by linarith [b.2.2.1]
  have pm := lt_of_lt_of_le (by positivity : 0 < 1/(C:ℝ)) pl
  have pm' : (mass P:ℝ) < 1 := by exact_mod_cast ph
  let ρ := (ξ:ℝ)/(mass P:ℝ)
  have r : 0 < ρ := div_pos pos pm
  have u : ρ ≤ 8*κ M*C := by
    refine (div_le_div₀ (pos.le.trans xh) xh (by positivity) pl).trans ?_
    rw [one_div,div_inv_eq_mul]
  have w : ρ ≤ 1/2 := u.trans small
  have g : 1/log M ≤ ρ := by
    refine xl.trans ?_
    exact (le_div_iff₀ pm).mpr (mul_le_of_le_one_right pos.le pm'.le)
  refine ⟨by exact_mod_cast pos.le, by exact_mod_cast top,ρ,r.le,by linarith,
    (le_div_iff₀ (by positivity)).mp (u.trans rare),?_,?_⟩
  · rw [← cast_mass]
    exact (div_mul_cancel₀ _ pm.ne').symm
  · refine tail.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith only [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 1-ρ-1/log M by linarith)]

end
end Erdos287.Scheme16
