import Erdos287.Scheme17DensityInterval

/-! A separable harmonic majorant for both mixed products and the comparison. -/
namespace Erdos287.Scheme17Density
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


variable {a b d e X Y q s r t R : ℕ}

theorem tau_one (hd : 0 < d) : 1 ≤ τ d := by
  have h := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd.ne'⟩
  unfold τ
  exact_mod_cast h

theorem tau_nonneg (d : ℕ) : 0 ≤ τ d := Nat.cast_nonneg _

theorem tau_totient (hd : 0 < d) : τ d / d.totient ≤ (τ d)^2 / d := by
  have le : d ≤ d.divisors.card * d.totient := by
    calc
      _ = ∑ i ∈ d.divisors, i.totient := (Nat.sum_totient d).symm
      _ ≤ ∑ _ ∈ d.divisors, d.totient := sum_le_sum fun i hi =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hd)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have h : (d:ℝ) ≤ τ d * d.totient := by unfold τ;exact_mod_cast le
  have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [div_le_div_iff₀ ht (by positivity),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (tau_nonneg _)

theorem tau_lcm (hd : 0 < d) (he : 0 < e) : τ (d.lcm e) ≤ τ d * τ e := by
  have le := card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos hd he).ne'
    (Nat.lcm_dvd_mul d e))
  exact (Nat.cast_le.mpr le).trans (Scheme16Div.card_mul_real d e)

theorem interval_cost (hd : 0 < d) (he : 0 < e) (ha : a.Coprime d) (hb : b.Coprime e)
    (xy : X ≤ Y) :
    error X Y a d b e ≤ 2 * ((τ d)^2/d + (τ e)^2/e + ((τ d)^2/d)*((τ e)^2/e)) := by
  apply (interval_error hd he ha hb xy).trans
  simp only [mul_add,mul_div_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (tau_totient hd) (by norm_num))
    (mul_le_mul_of_nonneg_left (tau_totient he) (by norm_num))) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (τ d * τ e) / ((d.totient:ℝ)*e.totient) :=
      div_le_div_of_nonneg_right (tau_lcm hd he) (by positivity)
    _ = _ := mul_div_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul (tau_totient hd) (tau_totient he)
      (div_nonneg (tau_nonneg e) (by positivity)) (by positivity)

private theorem cost_algebra (u r t R A B : ℝ) (hu : 1 ≤ u) (hr : 0 < r)
    (ht : 0 < t) (ur : r ≤ R) (ut : t ≤ R) (hR : 1 ≤ R) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    2 * (A/(u*r) + B/(u*t) + (A/(u*r))*(B/(u*t))) ≤ 6*R*(A*B)/(u*r*t) := by
  have hp : 0 < u := by linarith
  have pa : 0 < A := by linarith
  have pb : 0 < B := by linarith
  suffices H : A*t + B*r + A*B/u ≤ 3*R*(A*B) by
    calc
      _ = 2*(A*t + B*r + A*B/u)/(u*r*t) := by field_simp
      _ ≤ 2*(3*R*(A*B))/(u*r*t) := by gcongr
      _ = _ := by ring
  have h1 : A*t ≤ R*(A*B) := calc
    _ ≤ (A*B)*R := mul_le_mul (le_mul_of_one_le_right pa.le hb) ut ht.le (by positivity)
    _ = _ := mul_comm _ _
  have h2 : B*r ≤ R*(A*B) := calc
    _ ≤ (A*B)*R := mul_le_mul (le_mul_of_one_le_left pb.le ha) ur hr.le (by positivity)
    _ = _ := mul_comm _ _
  have h3 := (div_le_self (show 0 ≤ A*B by positivity) hu).trans
    (le_mul_of_one_le_left (by positivity) hR)
  linarith

theorem interval_product (hq : 0 < q) (hs : 0 < s) (hr : r ∈ Icc 1 R) (ht : t ∈ Icc 1 R)
    (ha : a.Coprime (q*s*r)) (hb : b.Coprime (q*s*t)) (xy : X ≤ Y) :
    error X Y a (q*s*r) b (q*s*t) ≤
      6 * R * (τ q * τ s * τ r * τ t)^4 / ((q:ℝ)*s*r*t) := by
  obtain ⟨pr,ur⟩ := mem_Icc.mp hr
  obtain ⟨pt,ut⟩ := mem_Icc.mp ht
  have pd : 0 < q*s*r := Nat.mul_pos (Nat.mul_pos hq hs) pr
  have pe : 0 < q*s*t := Nat.mul_pos (Nat.mul_pos hq hs) pt
  have h := interval_cost pd pe ha hb xy
  push_cast at h
  apply h.trans
  refine (cost_algebra _ _ _ R _ _ (by exact_mod_cast Nat.mul_pos hq hs)
    (by exact_mod_cast pr) (by exact_mod_cast pt) (by exact_mod_cast ur)
    (by exact_mod_cast ut) (by exact_mod_cast pr.trans ur)
    (one_le_pow₀ (tau_one pd)) (one_le_pow₀ (tau_one pe))).trans ?_
  have f (i : ℕ) : τ (q*s*i) ≤ τ q * τ s * τ i :=
    (Scheme16Div.card_mul_real (q*s) i).trans
      (mul_le_mul_of_nonneg_right (Scheme16Div.card_mul_real q s) (tau_nonneg i))
  have hr' := (f r).trans (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (tau_nonneg q) (tau_nonneg s)) (tau_nonneg r)) (tau_one pt))
  have ht' := (f t).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_nonneg (tau_nonneg q) (tau_nonneg s)) (tau_one pr)) (tau_nonneg t))
  rw [show (τ q * τ s * τ r * τ t)^4 = _ from pow_add (τ q * τ s * τ r * τ t) 2 2]
  have hd := tau_nonneg (q*s*r)
  have he := tau_nonneg (q*s*t)
  gcongr

end
end Erdos287.Scheme17Density

