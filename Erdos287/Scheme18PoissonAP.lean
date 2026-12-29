import Erdos287.Scheme18PoissonModes

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {Φ : ℝ → ℂ}

def term (Φ : ℝ → ℂ) (r x : ℝ) (h : ℤ) : ℂ := phase x h * 𝓕 Φ (r*h)

def truncated (Φ : ℝ → ℂ) (r x : ℝ) (H : ℕ) : ℂ :=
  (r:ℂ) * ((∫ u, Φ u) + modes (term Φ r x) H)

theorem term_bound (hf : ContDiff ℝ (⊤ : ℕ∞) Φ) (hs : HasCompactSupport Φ)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (h : ℤ) (k : ℕ) :
    |(h:ℝ)|^k * ‖term Φ r x h‖ ≤ decayCost Φ k / r^k := by
  rw [term,norm_mul,phase_norm,one_mul,le_div_iff₀ (by positivity)]
  have t := fourier_decay hf hs k (r*h)
  rw [abs_mul,abs_of_pos hr,mul_pow] at t
  rw [mul_comm _ (r^k),←mul_assoc]
  exact t

theorem term_zero (Φ : ℝ → ℂ) (r x : ℝ) : term Φ r x 0 = ∫ v, Φ v := by
  simp [term, phase_exp, transform_integral]

/-- Integer frequencies of both signs, with the zero frequency written separately.
The uniform tail comes from the (k+1)-st derivative and one summation. -/
theorem poisson_ap (hf : ContDiff ℝ (⊤ : ℕ∞) Φ) (hs : HasCompactSupport Φ)
    {M : ℝ} (hm : 0 < M) (a : ℤ) {Q H k : ℕ} (hq : 0 < Q) (hp : 1 ≤ H) (hk : 1 ≤ k) :
    ‖progression Φ M a Q - truncated Φ (M/Q) ((a:ℝ)/Q) H‖ ≤
      2 * decayCost Φ (k+1) / ((M/Q)*H)^k := by
  let r := M / (Q:ℝ)
  have rp : 0 < r := by unfold r;positivity
  let f := term Φ r ((a:ℝ)/Q)
  have eq : f 0 = ∫ v, Φ v := term_zero _ _ _
  have t := (truncate_int f hk hp
    (div_nonneg (cost_nonneg Φ (k+1)) (pow_nonneg rp.le _))
    (fun h => term_bound hf hs rp _ h (k+1))).2
  rw [poisson_ap_exact hf hs hm a hq]
  change ‖(r:ℂ) * (∑' i, f i) - (r:ℂ) * ((∫ u, Φ u) + modes f H)‖ ≤ _
  rw [← eq,←mul_sub,←sub_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  apply (mul_le_mul_of_nonneg_left t rp.le).trans_eq
  change _ = 2 * decayCost Φ (k+1) / (r*H)^k
  rw [mul_pow,pow_succ]
  field_simp

theorem poisson_ap_long (hf : ContDiff ℝ (⊤ : ℕ∞) Φ) (hs : HasCompactSupport Φ)
    {M : ℝ} (a : ℤ) {Q H k : ℕ} (hq : 0 < Q) (large : (Q:ℝ) ≤ M)
    (hp : 1 ≤ H) (hk : 1 ≤ k) :
    ∃ E : ℂ, progression Φ M a Q = truncated Φ (M/Q) ((a:ℝ)/Q) H + E ∧
      ‖E‖ ≤ 2 * decayCost Φ (k+1) * (M/Q) / ((M/Q)*H)^k := by
  have mq : 1 ≤ M / (Q:ℝ) := (one_le_div (by positivity)).mpr large
  refine ⟨progression Φ M a Q - truncated Φ (M/Q) ((a:ℝ)/Q) H,by abel,?_⟩
  have pos : 0 < M := lt_of_lt_of_le (by positivity) large
  have h := poisson_ap hf hs pos a hq hp hk
  have nn := cost_nonneg Φ (k+1)
  exact h.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) mq)
    (by positivity))

end
end Erdos287.Scheme18Poisson

