import Erdos287.Scheme18PoissonScale

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {Φ : ℝ → ℂ}

def decayCost (Φ : ℝ → ℂ) (k : ℕ) : ℝ :=
  (∫ v, ‖iteratedDeriv k Φ v‖) / (2 * π)^k

theorem cost_nonneg (Φ : ℝ → ℂ) (k : ℕ) : 0 ≤ decayCost Φ k :=
  div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)

theorem compact_iterate (hs : HasCompactSupport Φ) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k Φ) := by
  induction k with
  | zero => simpa using hs
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem fourier_bound (Φ : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 Φ x‖ ≤ ∫ v, ‖Φ v‖ := by
  rw [Real.fourier_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp

theorem fourier_decay (hf : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hs : HasCompactSupport Φ) (k : ℕ) (x : ℝ) :
    |x|^k * ‖𝓕 Φ x‖ ≤ decayCost Φ k := by
  have hi : ∀ n : ℕ, (↑n:ℕ∞) ≤ ⊤ → Integrable (iteratedDeriv n Φ) :=
    fun n hn => (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr hn)).integrable_of_hasCompactSupport
      (compact_iterate hs n)
  have h := fourier_bound (iteratedDeriv k Φ) x
  rw [Real.fourier_iteratedDeriv hf hi le_top] at h
  simp only [norm_smul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_pow,mul_one,
    Complex.norm_ofNat,abs_of_pos Real.pi_pos,mul_pow] at h
  rw [decayCost,le_div_iff₀ (by positivity)]
  rw [mul_pow, mul_comm _ ((2:ℝ)^k*π^k), ← mul_assoc]
  exact h

theorem transform_integral (Φ : ℝ → ℂ) : 𝓕 Φ 0 = ∫ v, Φ v := by
  rw [fourier_real_eq_integral_exp_smul]
  simp

theorem tail_difference (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    1/(x+1)^(k+1) ≤ 1/x^k - 1/(x+1)^k := by
  have h := pow_le_pow_left₀ hx.le (show x ≤ x+1 by linarith) (k-1)
  have mul : x^k*(x+1) ≤ x*(x+1)^k := by
    have eq : k-1+1=k := by omega
    rw [←eq,pow_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤x*(x+1) by positivity)]
  rw [pow_succ]
  field_simp
  linarith only [mul,pow_le_pow_left₀ hx.le (show x≤x+1 by linarith) k]

theorem tail_nat {f : ℕ → ℝ} {C : ℝ} {k H : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ H)
    (cp : 0 ≤ C) (nn : ∀ i, 0 ≤ f i)
    (bound : ∀ i : ℕ, ((i:ℝ)+H+1)^(k+1)*f i ≤ C) :
    Summable f ∧ ∑' i, f i ≤ C / (H:ℝ)^k := by
  let g (i : ℕ) := C / ((i:ℝ)+H)^k
  have aux (n : ℕ) : ∑ i ∈ range n, f i ≤ C / (H:ℝ)^k := by
    calc
      _ ≤ ∑ i ∈ range n, (g i - g (i+1)) := by
        apply sum_le_sum
        intro i _
        have p : 0 < (i:ℝ)+H := by positivity
        apply le_trans (b:=C * (1 / ((i:ℝ)+H+1)^(k+1)))
        · rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm];exact bound i
        · apply (mul_le_mul_of_nonneg_left (tail_difference k hk p) cp).trans_eq
          unfold g
          rw [mul_sub,mul_one_div,mul_one_div,Nat.cast_add,Nat.cast_one,add_right_comm]
      _ ≤ _ := by
        rw [sum_range_sub']
        exact (sub_le_self _ (by unfold g; positivity)).trans_eq (by simp [g])
  have sm := summable_of_sum_range_le nn aux
  exact ⟨sm,sm.tsum_le_of_sum_range_le aux⟩

end
end Erdos287.Scheme18Poisson

