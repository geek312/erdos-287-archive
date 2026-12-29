import Erdos287.Scheme16LongEntries

/-! Type I total and weighted divisor moments, with logarithmic losses. -/
namespace Erdos287.Scheme16Long
open Finset Scheme16Div
noncomputable section
set_option maxHeartbeats 850000

private def f (k a : ℕ) := (tau a)^k / a

private theorem nn (k a : ℕ) : 0 ≤ f k a := div_nonneg (pow_nonneg (tau_nn _) _) (by positivity)

theorem linear_sum (R : ℕ) (rp : 0 < R) :
    ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, tau (a*b) ≤ (R:ℝ)^2 * (1+Real.log R)^8 := by
  have major (a : ℕ) (ha : a ∈ Icc 1 R) : tau a ≤ (R:ℝ)*f 1 a := by
    obtain ⟨p,r⟩ := mem_Icc.mp ha
    have ap : (0:ℝ)<a := by exact_mod_cast p
    unfold f
    rw [pow_one,← mul_div_assoc,le_div_iff₀ ap,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast r) (tau_nn a)
  have h : (1:ℝ) ≤ 1+Real.log R := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast rp))
  calc
    _ ≤ ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, (R:ℝ)^2 * (f 1 a * f 1 b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply le_trans (card_mul_real a b)
      rw [sq,mul_mul_mul_comm]
      exact mul_le_mul (major a ha) (major b hb) (tau_nn b)
        (mul_nonneg (by positivity) (nn _ _))
    _ = (R:ℝ)^2 * (∑ a ∈ Icc 1 R, f 1 a)^2 := by simp only [← mul_sum,sq,sum_mul]
    _ ≤ (R:ℝ)^2 * ((1+Real.log R)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun _ _ => nn _ _))
        (harmonic 1 R rp) _) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (by positivity)

private theorem major (R d a b : ℕ) (dp : 0<d) (ap : 0<a) (bp : 0<b) (h : d*b≤R) :
    tau (d*a*(d*b)) * ((d:ℝ)/(d*a:ℕ)) ≤ (R:ℝ)*(f 2 d*(f 1 a*f 1 b)) := by
  have dt : (0:ℝ)<d := by positivity
  have at' : (0:ℝ)<a := by positivity
  have bt : (0:ℝ)<b := by positivity
  have t : tau (d*a*(d*b)) ≤ tau d*tau a*(tau d*tau b) :=
    (card_mul_real _ _).trans (mul_le_mul (card_mul_real _ _) (card_mul_real _ _)
      (tau_nn _) (mul_nonneg (tau_nn _) (tau_nn _)))
  apply le_trans (mul_le_mul_of_nonneg_right t (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (d:ℝ)*b ≤ R by exact_mod_cast h)
    (mul_nonneg (nn _ _) (mul_nonneg (nn _ _) (nn _ _))))
  unfold f
  push_cast
  field_simp
  exact le_of_eq (by ring)

theorem gcd_sum (R : ℕ) (rp : 0<R) :
    ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, tau (a*b) * ((a.gcd b:ℝ)/a) ≤
      (R:ℝ) * (1+Real.log R)^8 := by
  let I := Icc 1 R
  let g : ℕ × ℕ → ℕ × ℕ × ℕ := fun z =>
    (z.1.gcd z.2,z.1/(z.1.gcd z.2),z.2/(z.1.gcd z.2))
  let w : ℕ × ℕ × ℕ → ℝ := fun z => (R:ℝ)*(f 2 z.1*(f 1 z.2.1 * f 1 z.2.2))
  let v : ℕ × ℕ → ℝ := fun z => tau (z.1*z.2) * ((z.1.gcd z.2:ℝ)/z.1)
  have l (z : ℕ × ℕ) : (g z).1 * (g z).2.1 = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have r (z : ℕ × ℕ) : (g z).1 * (g z).2.2 = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have inj : Function.Injective g := fun z y e => Prod.ext
    ((l z).symm.trans (by rw [e,l])) ((r z).symm.trans (by rw [e,r]))
  have sub (z : ℕ × ℕ) (hz : z ∈ I ×ˢ I) : g z ∈ I ×ˢ I ×ˢ I := by
    obtain ⟨a,b⟩ := mem_product.mp hz
    obtain ⟨p,x⟩ := mem_Icc.mp a
    obtain ⟨q,y⟩ := mem_Icc.mp b
    have dp := Nat.gcd_pos_of_pos_left z.2 p
    have dx := Nat.le_of_dvd p (Nat.gcd_dvd_left z.1 z.2)
    have dy := Nat.le_of_dvd q (Nat.gcd_dvd_right z.1 z.2)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨dp,dx.trans x⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.div_pos dx dp,(Nat.div_le_self _ _).trans x⟩,
       mem_Icc.mpr ⟨Nat.div_pos dy dp,(Nat.div_le_self _ _).trans y⟩⟩⟩
  calc
    _ = ∑ z ∈ I ×ˢ I, v z := by rw [sum_product]
    _ ≤ ∑ z ∈ (I ×ˢ I).image g, w z := by
      rw [sum_image inj.injOn]
      apply sum_le_sum
      intro z hz
      obtain ⟨d,a⟩ := mem_product.mp (sub z hz)
      obtain ⟨p,q⟩ := mem_product.mp a
      have h := major R _ _ _ (mem_Icc.mp d).1 (mem_Icc.mp p).1 (mem_Icc.mp q).1
        (show (g z).1 * (g z).2.2 ≤ R by rw [r]; exact (mem_Icc.mp (mem_product.mp hz).2).2)
      rw [l,r] at h
      exact h
    _ ≤ ∑ z ∈ I ×ˢ I ×ˢ I, w z := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact sub p hp
      · exact fun _ _ _ => mul_nonneg (by positivity)
          (mul_nonneg (nn _ _) (mul_nonneg (nn _ _) (nn _ _)))
    _ = (R:ℝ)*((∑ d ∈ I, f 2 d)*((∑ a ∈ I, f 1 a)^2)) := by
      simp only [w,sum_product,← mul_sum,sq,sum_mul]
    _ ≤ (R:ℝ)*((1+Real.log R)^4 * ((1+Real.log R)^2)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (harmonic 2 R rp)
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ => nn _ _)) (harmonic 1 R rp) _)
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

end
end Erdos287.Scheme16Long

