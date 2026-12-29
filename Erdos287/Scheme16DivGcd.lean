import Erdos287.Scheme16DivHarmonic

/-! The gcd loss in a progression reduces to one more divisor of its step. -/
namespace Erdos287.Scheme16Div
open Finset

theorem gcd_moment (k : ℕ) {J D : ℕ} (hj : 0 < J) (hd : 0 < D) :
    ∑ l ∈ Icc 1 J, (l.divisors.card : ℝ)^k * l.gcd D / l ≤
      (D.divisors.card : ℝ)^(k+1) * (1+Real.log J)^(2^k : ℕ) := by
  let f : ℕ → ℕ × ℕ := fun l => (l.gcd D,l/l.gcd D)
  let T := D.divisors ×ˢ Icc 1 J
  let w : ℕ × ℕ → ℝ := fun x =>
    (D.divisors.card : ℝ)^k * ((x.2.divisors.card : ℝ)^k / x.2)
  have m (l : ℕ) : (f l).1 * (f l).2 = l := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have inj : Function.Injective f := by
    intro i j eq
    exact (m i).symm.trans (by rw [eq,m j])
  have sub : (Icc 1 J).image f ⊆ T := by
    intro z hz
    obtain ⟨l,h,rfl⟩ := mem_image.mp hz
    obtain ⟨p,u⟩ := mem_Icc.mp h
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hd.ne'⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ p), (Nat.div_le_self _ _).trans u⟩⟩
  calc
    _ ≤ ∑ l ∈ Icc 1 J, w (f l) := by
      apply sum_le_sum
      intro l h
      let g := l.gcd D
      let r := l/g
      have p : 0 < l := (mem_Icc.mp h).1
      have gp : 0 < (g:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left D p
      have prod : g*r = l := m l
      have card : (l.divisors.card : ℝ) ≤ D.divisors.card * (r.divisors.card : ℝ) := by
        have h := card_mul_real g r
        rw [prod] at h
        apply le_trans h
        have ss := card_le_card (Nat.divisors_subset_of_dvd hd.ne' (Nat.gcd_dvd_right l D))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ss) (Nat.cast_nonneg _)
      change _ ≤ (D.divisors.card : ℝ)^k * ((r.divisors.card : ℝ)^k / r)
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) card k)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg l))
      have eq : (l:ℝ) = (r:ℝ)*g := by exact_mod_cast prod.symm.trans (mul_comm _ _)
      rw [eq,mul_pow,mul_div_mul_right _ _ gp.ne',mul_div_assoc]
    _ = ∑ x ∈ (Icc 1 J).image f, w x := (sum_image inj.injOn).symm
    _ ≤ ∑ x ∈ T, w x := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold w; positivity)
    _ = (D.divisors.card:ℝ)^(k+1) *
        ∑ n ∈ Icc 1 J, (n.divisors.card : ℝ)^k / n := by
      unfold w T
      rw [sum_product]
      simp only [← mul_sum,sum_const,nsmul_eq_mul,pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic k J hj) (by positivity)

end Erdos287.Scheme16Div

