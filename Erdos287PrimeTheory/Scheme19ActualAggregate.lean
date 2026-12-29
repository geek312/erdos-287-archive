import Erdos287PrimeTheory.Scheme19ActualEstimate

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {N U B D r K : ℕ}

theorem column_price (l : Limits N U B) (dp : 0 < D) (rp : 0 < r)
    (h : ((D*r:ℕ):ℝ) ≤ far N) :
    |columnPrime N U D (D*r)| ≤ prices N D r +
      10*gain N B * (2*log N)^2 * (tau D^3/D) * wt r := by
  have lp := zero_lt_one.trans_le l.lg
  by_cases odd : Odd (D*r)
  · rw [columnPrime_open N U D _ dp]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ e ∈ D.divisors, ((∑ a ∈ Icc 1 N, clipped N (D*r*e*a)) +
          10*gain N B * wt (D*r) * tau D * (2*log N)^2) := by
        apply sum_le_sum
        intro e he
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _)).trans
          (line_price l (Nat.mul_pos dp rp) h odd dp (dvd_mul_right D r) he)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,prices]
        apply add_le_add le_rfl
        have w := mul_le_mul_of_nonneg_left (wt_mul D r)
          (show 0 ≤ 10*gain N B*tau D*tau D*(2*log N)^2 by unfold gain tau;positivity)
        unfold wt tau at w ⊢
        convert w using 1 <;> ring
  rw [columnPrime_even odd,abs_zero]
  exact add_nonneg (prices_pos _ _ _) (by unfold gain tau wt; positivity)

def stripSum (N U : ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ D ∈ Icc 1 N, ∑ r ∈ Icc 1 N, w D r * columnPrime N U D (D*r)

def Light (N K : ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ D ∈ Icc 1 N, ∀ r ∈ Icc 1 N, w D r ≠ 0 →
     ((D*r:ℕ):ℝ) ≤ far N ∧ |w D r| ≤ tau D^K

theorem sum_columns (l : Limits N U B) {w : ℕ → ℕ → ℝ} (s : Light N K w) :
    |stripSum N U w| ≤
      (∑ m ∈ rangeBV N, tau m ^ (K+4) * discrepancy N m) +
      10 * gain N B * (2*log N)^(2+(2^(K+3):ℕ)+2) := by
  have lp := zero_lt_one.trans_le l.lg
  have np : 0 < N := lt_of_lt_of_le (by decide) l.pos
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ D ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (tau D^K * prices N D r +
         10*gain N B * (2*log N)^2 * (tau D^(K+3)/D) * wt r) := by
      apply sum_le_sum
      intro D hd
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro r hr
      by_cases z : w D r = 0
      · rw [z,zero_mul,abs_zero]
        exact add_nonneg (mul_nonneg (by unfold tau;positivity) (prices_pos _ _ _))
          (by unfold tau gain wt; positivity)
      obtain ⟨h,b⟩ := s D hd r hr z
      rw [abs_mul]
      apply (mul_le_mul b (column_price l (mem_Icc.mp hd).1 (mem_Icc.mp hr).1 h)
        (abs_nonneg _) (by unfold tau;positivity)).trans
      rw [pow_add]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum,←sum_mul]
      apply add_le_add
      · simpa only [←mul_sum] using sum_prices N K
      rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
      apply mul_le_mul _ _ (sum_nonneg fun r _ => wt_nonneg _) (by unfold gain; positivity)
      · exact mul_le_mul_of_nonneg_left (harmonic_bound (K+3) np l.lg) (by unfold gain; positivity)
      · simpa only [wt,pow_one, show (2^1:ℕ) = 2 by decide] using harmonic_bound 1 np l.lg

theorem actual_rows_negligible {w : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ᶠ N : ℕ in atTop, Light N K (w N)) :
    negligible (fun N => stripSum N (cutU N) (w N)) := by
  let a : ℕ := 2^(2*(K+4)+1)
  let b : ℕ := 2+2^(K+3)+2
  apply absorb 17 (a+b)
  intro B
  filter_upwards [h,limits_eventual B,weighted_disc_control (K+4) B] with N hs l u
  apply (sum_columns l hs).trans
  have v : 1 ≤ 2*log N := by linarith [l.lg]
  have o := gain_nn (B:=B) l.lg
  have pa := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (Nat.le_add_right a b))
    (show 0 ≤ 7 * gain N B by positivity)
  have pb := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (Nat.le_add_left b a))
    (show 0 ≤ 10 * gain N B by positivity)
  change _ ≤ 7*gain N B*(2*log N)^a at u
  change _ + 10*gain N B*(2*log N)^b ≤ _
  linarith only [u,pa,pb]

end
end Erdos287PrimeTheory.Scheme19Actual
