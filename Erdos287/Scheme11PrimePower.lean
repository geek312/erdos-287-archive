import Erdos287.Scheme10FarRosser
import Mathlib.NumberTheory.Chebyshev

/-! The nonprime part of a von Mangoldt sum on a sampled affine progression.
Injectivity allows charging each prime power at most once. -/
namespace Erdos287.Scheme11PrimePower
open Finset ArithmeticFunction Chebyshev Scheme9Isolation Scheme10Far
open scoped Classical
noncomputable section

variable {T : Finset ℕ} {f : ℕ → ℕ} {U : ℕ} {w : ℕ → ℝ} {B : ℝ}

theorem charge_prime_powers (hB : 0 ≤ B) (inj : Set.InjOn f ↑T)
    (bounds : ∀ n ∈ T, 1 ≤ f n ∧ f n ≤ U) (cap : ∀ n ∈ T, w n ≤ B) :
    (∑ n ∈ T, w n * Scheme10Far.tail f n) ≤ B * (psi U - theta U) := by
  have nn (n : ℕ) : 0 ≤ Scheme10Far.tail f n := by
    unfold Scheme10Far.tail
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  calc
    _ ≤ ∑ n ∈ T, B * Scheme10Far.tail f n :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (cap n hn) (nn n)
    _ ≤ _ := by
      rw [← mul_sum,psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      apply mul_le_mul_of_nonneg_left _ hB
      let S := T.filter fun n => ¬ Nat.Prime (f n)
      have e : (∑ n ∈ T, Scheme10Far.tail f n) = ∑ k ∈ S.image f, vonMangoldt k := by
        rw [sum_image (inj.mono (show ↑S ⊆ (↑T : Set ℕ) from filter_subset _ _))]
        unfold S
        rw [sum_filter]
        simp [Scheme10Far.tail]
      rw [e]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      obtain ⟨h,hp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr (bounds n h),hp⟩

theorem primePower_cost (hU : 1 ≤ U) (hB : 0 ≤ B) (inj : Set.InjOn f ↑T)
    (bounds : ∀ n ∈ T, 1 ≤ f n ∧ f n ≤ U) (cap : ∀ n ∈ T, w n ≤ B) :
    (∑ n ∈ T, w n * Scheme10Far.tail f n) ≤ B * (2 * Real.sqrt U * Real.log U) :=
  (charge_prime_powers hB inj bounds cap).trans
    (mul_le_mul_of_nonneg_left (psi_sub_theta_le (by exact_mod_cast hU)) hB)

/-- A second, logarithm-free bound by the Costa-Pereira inequality. -/
theorem primePower_cost_sqrt (hU : 1 ≤ U) (hB : 0 ≤ B) (inj : Set.InjOn f ↑T)
    (bounds : ∀ n ∈ T, 1 ≤ f n ∧ f n ≤ U) (cap : ∀ n ∈ T, w n ≤ B) :
    (∑ n ∈ T, w n * Scheme10Far.tail f n) ≤ B * (17 * Real.sqrt U) := by
  refine (charge_prime_powers hB inj bounds cap).trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hu : (1:ℝ) ≤ U := by exact_mod_cast hU
  have term (a : ℝ) (ha : 2 ≤ a) :
      psi ((U:ℝ)^a⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt U := by
    apply (psi_le_const_mul_self (by positivity)).trans
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hu
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ha
  have lc : (Real.log 4 + 4)*3 ≤ 17 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  refine (psi_sub_theta_le_psi_add_psi_add_psi U).trans ?_
  linarith only [term 2 le_rfl,term 3 (by norm_num),term 5 (by norm_num),
    mul_le_mul_of_nonneg_right lc (Real.sqrt_nonneg U)]

variable {m : ℕ}

theorem form_injective (F : Grid 1032 m) (φ : Fin 5 → Fin 1032)
    (g : Fin 5) (i : Fin m) : Function.Injective (form F φ g i) := by
  have a : 0 < F.slope (φ g) i :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.scale_pos
      (Nat.mul_pos (by decide) F.step_pos)) (F.site_dvd _ _)) (F.site_bound _ _).1
  exact fun _ _ e => Nat.eq_of_mul_eq_mul_left a (Nat.add_right_cancel e)

theorem weight_cap (Y : SelbergData m) (F : Grid 1032 m) (φ : Fin 5 → Fin 1032) (n : ℕ) :
    Y.weight F φ n ≤ (∑ d ∈ Y.support, |Y.coeff d|)^2 := by
  unfold SelbergData.weight
  split
  · rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    split
    · exact le_rfl
    · simp
  · exact sq_nonneg _

/-- A direct bound for the actual term in the site budget, using the
one-norm of the coefficients of the Selberg square. -/
theorem far_primePower_cost (Y : SelbergData m) (F : Grid 1032 m)
    (φ : Fin 5 → Fin 1032) (g : Fin 5) (i : Fin m)
    (hU : 1 ≤ U) (hi : ∀ n ∈ T, form F φ g i n ≤ U) :
    (∑ n ∈ T, Y.weight F φ n * Scheme10Far.tail (form F φ g i) n) ≤
      (∑ d ∈ Y.support, |Y.coeff d|)^2 * (Real.sqrt U * min (2 * Real.log U) 17) := by
  have inj := (form_injective F φ g i).injOn (s:=↑T)
  have bounds : ∀ n ∈ T, 1 ≤ form F φ g i n ∧ form F φ g i n ≤ U :=
    fun n hn => ⟨Nat.succ_pos _,hi n hn⟩
  have cap := fun n (_ : n ∈ T) => weight_cap Y F φ n
  rcases le_total (2*Real.log U) 17 with le | le
  · rw [min_eq_left le,← mul_assoc (Real.sqrt U),mul_comm (Real.sqrt U) 2]
    exact primePower_cost hU (sq_nonneg _) inj bounds cap
  · rw [min_eq_right le,mul_comm (Real.sqrt U) 17]
    exact primePower_cost_sqrt hU (sq_nonneg _) inj bounds cap

/-- At a large endpoint the square-root term in the Costa-Pereira
majorant can be estimated separately from the cubic and fifth roots. -/
theorem large_endpoint {x : ℝ} (size : 64^8 ≤ x) :
    psi x - theta x ≤ 2 * Real.sqrt x := by
  have hx : 1 ≤ x := by linarith
  have xp : 0 < x := zero_lt_one.trans_le hx
  have gain : 64 ≤ x^(1/8:ℝ) := by
    calc
      (64:ℝ) = ((64:ℝ)^8)^(1/8:ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 64)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) size (by norm_num)
  have saving (a : ℝ) (ha : a ≤ 3/8) : 64*x^a ≤ Real.sqrt x := by
    apply (mul_le_mul_of_nonneg_right gain (by positivity : 0 ≤ x^a)).trans
    rw [← Real.rpow_add xp, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have small (a : ℝ) (ha : a ≤ 3/8) : psi (x^a) ≤ 6*(Real.sqrt x/64) := by
    apply (psi_le_const_mul_self (by positivity)).trans
    apply mul_le_mul _ (by linarith [saving a ha]) (by positivity) (by norm_num)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have upper : psi (x^(2:ℝ)⁻¹) ≤ 3/2 * Real.sqrt x + 8*(Real.sqrt x/64) := by
    rw [← one_div,← Real.sqrt_eq_rpow]
    apply (psi_le (by simpa using (Real.sqrt_le_sqrt hx))).trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    · rw [Real.log_sqrt xp.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul xp.le]
      have hl := Real.log_le_rpow_div (ε:=1/8) xp.le (by norm_num)
      have prod := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x^((1/2:ℝ)*(1/2)))
      rw [← mul_div_assoc (x^((1/2:ℝ)*(1/2))) (x^(1/8:ℝ)) (1/8),← Real.rpow_add xp] at prod
      have saved := saving ((1/2:ℝ)*(1/2)+1/8) (by norm_num)
      rw [Real.sqrt_eq_rpow] at saved
      linarith
  exact (psi_sub_theta_le_psi_add_psi_add_psi x).trans (by
    linarith only [upper,small ((3:ℝ)⁻¹) (by norm_num),small ((5:ℝ)⁻¹) (by norm_num),
      Real.sqrt_nonneg x])

theorem primePower_cost_large (hU : 64^8 ≤ U) (hB : 0 ≤ B) (inj : Set.InjOn f ↑T)
    (bounds : ∀ n ∈ T, 1 ≤ f n ∧ f n ≤ U) (cap : ∀ n ∈ T, w n ≤ B) :
    (∑ n ∈ T, w n * Scheme10Far.tail f n) ≤ B * (2 * Real.sqrt U) :=
  (charge_prime_powers hB inj bounds cap).trans
    (mul_le_mul_of_nonneg_left (large_endpoint (by exact_mod_cast hU)) hB)

end
end Erdos287.Scheme11PrimePower
