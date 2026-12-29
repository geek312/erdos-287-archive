import Erdos287PrimeTheory.DirectionOne.Assembly

/-!
# An explicit dyadic Chen bound from the continuous Rosser profiles

We evaluate the elementary majorant for the ordinary and switched losses
by partial fractions. A cubic correction on the first part of the band
preserves enough of the margin to obtain a coefficient of 31/200.
This counts companions with at most two prime factors, with multiplicity.
-/

open Filter MeasureTheory
open scoped Topology Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

private theorem log_quadratic_bound {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.log (1+x) ≤ x - x^2/4 := by
  have h : x * (3/4) ≤ x - x^2/4 := by nlinarith
  have h0 : 0 ≤ x - x^2/4 := le_trans (by positivity) h
  have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ x*(3/4)) h 2
  exact (Real.log_le_iff_le_exp (by positivity)).mpr
    ((show 1+x ≤ 1+(x-x^2/4)+(x-x^2/4)^2/2 by nlinarith only [h2,sq_nonneg x]).trans
      (Real.quadratic_le_exp_of_nonneg h0))

/-- On the band 0 ≤ v ≤ 1 the cubic term improves the quadratic majorant. -/
theorem jCorrection_cubic {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    jCorrection v ≤ v^2/4 - v^3/12 := by
  unfold jCorrection
  rw [max_eq_right hv]
  calc
    _ ≤ ∫ x in (0:ℝ)..v, x/2 - x^2/4 := by
      apply intervalIntegral.integral_mono_on hv (jContinuous.intervalIntegrable ..)
        ((by fun_prop : Continuous (fun x : ℝ => x/2 - x^2/4)).intervalIntegrable ..)
      intro x hx
      rw [jKernel,max_eq_right hx.1]
      apply (div_le_iff₀ (by linarith [hx.1] : 0 < 2+x)).mpr
      linarith only [log_quadratic_bound hx.1 (hx.2.trans hv1),
        mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (hx.2.trans hv1))]
    _ = _ := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun x : ℝ => x/2)).intervalIntegrable ..)
        ((by fun_prop : Continuous (fun x : ℝ => x^2/4)).intervalIntegrable ..),
        intervalIntegral.integral_div, intervalIntegral.integral_div, integral_id, integral_pow]
      norm_num
      ring

private def part (A B C D E t : ℝ) :=
  A * t⁻¹ + B * (1/2-t)⁻¹ - C * (2/3-t)⁻¹ - D - E*t

private lemma part_int (A B C D E : ℝ) {l r : ℝ}
    (hl : 0 < l) (h : l ≤ r) (hr : r < 1/2) :
    IntervalIntegrable (part A B C D E) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le h]
  unfold part
  fun_prop (disch := intro x hx; linarith [hx.1,hx.2])

private lemma part_integral (A B C D E : ℝ) {l r : ℝ}
    (hl : 0 < l) (h : l ≤ r) (hr : r < 1/2) :
    (∫ t in l..r, part A B C D E t) =
      A * Real.log (r/l) + B * Real.log ((1/2-l)/(1/2-r))
       - C * Real.log ((2/3-l)/(2/3-r)) - D*(r-l) - E*(r^2-l^2)/2 := by
  have ha : IntervalIntegrable (fun t : ℝ => A * t⁻¹) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hl.trans_le hx.1).ne')
  have hi (z w : ℝ) (hz : r < z) :
      IntervalIntegrable (fun t : ℝ => w * (z-t)⁻¹) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun x hx => (sub_pos.mpr (hx.2.trans_lt hz)).ne')
  have hb := hi (1/2) B hr
  have hc := hi (2/3) C (by linarith)
  have he : IntervalIntegrable (fun t : ℝ => E*t) volume l r :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  have hlog (z : ℝ) (hz : r < z) :
      (∫ t in l..r, (z-t)⁻¹) = Real.log ((z-l)/(z-r)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) z]
    exact integral_inv_of_pos (by linarith) (by linarith)
  unfold part
  rw [intervalIntegral.integral_sub (((ha.add hb).sub hc).sub intervalIntegrable_const) he,
    intervalIntegral.integral_sub ((ha.add hb).sub hc) intervalIntegrable_const,
    intervalIntegral.integral_sub (ha.add hb) hc, intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hl (hl.trans_le h), hlog (1/2) hr, hlog (2/3) (by linarith),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring


private lemma lower_slice (t : ℝ) (ht : t ∈ Set.Icc (1/10 : ℝ) (1/5)) :
    chenLoss t ≤ part (25/6) 11 (3/2) (50/3) (250/3) t := by
  have ht₁ : 0 < t := by linarith [ht.1]
  have ht₂ : 0 < 1/2-t := by linarith [ht.2]
  have ht₃ : 0 < 2/3-t := by linarith [ht.2]
  have corr := jCorrection_cubic (v:=2-10*t) (by linarith [ht.2]) (by linarith [ht.1])
  apply le_trans (add_le_add (div_le_div_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) corr) (mul_pos ht₁ ht₂).le)
    (simplex_slice t ⟨ht.1, by linarith [ht.2]⟩))
  apply le_of_eq
  unfold part
  have hp : 0 < 1 - t*2 := by linarith
  have hq : 0 < 2 - t*3 := by linarith
  field_simp [hp.ne',hq.ne']
  ring_nf
  field_simp [hp.ne']
  ring

private lemma upper_slice (t : ℝ) (ht : t ∈ Set.Icc (1/5 : ℝ) (1/3)) :
    chenLoss t ≤ part (7/2) 2 (3/2) 0 0 t := by
  have ht₁ : 0 < t := by linarith [ht.1]
  have ht₂ : 0 < 1/2-t := by linarith [ht.2]
  have ht₃ : 0 < 2/3-t := by linarith [ht.2]
  have corr : jCorrection (2-10*t) ≤ 0 := by
    simp only [jCorrection,max_eq_left (by linarith [ht.1] : 2-10*t ≤ 0),
      intervalIntegral.integral_same,le_refl]
  apply le_trans (add_le_add (div_le_div_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) corr) (mul_pos ht₁ ht₂).le)
    (simplex_slice t ⟨by linarith [ht.1],ht.2⟩))
  apply le_of_eq
  unfold part
  have hp : 0 < 1 - t*2 := by linarith
  have hq : 0 < 2 - t*3 := by linarith
  field_simp [hp.ne',hq.ne']
  ring

private theorem calibrated_loss_bound :
    (∫ t in (1/10:ℝ)..(1/3), chenLoss t) ≤
      (25/6)*Real.log 2 + 11*Real.log (4/3) -
      (3/2)*Real.log (17/14) - 35/12 + (7/2)*Real.log (5/3) +
      2*Real.log (9/5) - (3/2)*Real.log (7/5) := by
  have int {l r : ℝ} (hl : 1/10 ≤ l) (hr : r ≤ 1/3) (h : l ≤ r) :
      IntervalIntegrable chenLoss volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h]
    exact lossContinuous.mono (Set.Icc_subset_Icc hl hr)
  have ab := int (l:=1/10) (r:=1/5) le_rfl (by norm_num) (by norm_num)
  have bc := int (l:=1/5) (r:=1/3) (by norm_num) le_rfl (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals ab bc]
  apply le_trans (add_le_add
    (intervalIntegral.integral_mono_on (by norm_num) ab
      (part_int _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) lower_slice)
    (intervalIntegral.integral_mono_on (by norm_num) bc
      (part_int _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) upper_slice))
  rw [part_integral _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
    part_integral _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  linarith

private lemma log_four_thirds :
    Real.log (4/3) ≤ (287683:ℝ)/1000000 := by
  have h := Real.log_div_le_sum_range_add (x:=1/7) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private lemma log_five_thirds :
    Real.log (5/3) ≤ (510834:ℝ)/1000000 := by
  have h := Real.log_div_le_sum_range_add (x:=1/4) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private lemma log_nine_fifths :
    Real.log (9/5) ≤ (587812:ℝ)/1000000 := by
  have h := Real.log_div_le_sum_range_add (x:=2/7) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private lemma log_seventeen_fourteenths :
    (194156:ℝ)/1000000 ≤ Real.log (17/14) := by
  have h := Real.sum_range_le_log_div (x:=3/31) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private lemma log_seven_fifths :
    (336472:ℝ)/1000000 ≤ Real.log (7/5) := by
  have h := Real.sum_range_le_log_div (x:=1/6) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

/-- A direct bound on the original two-loss functional, in units of C₂. -/
theorem calibrated_chen_margin :
    (241/1000:ℝ) ≤ 4*Real.log 4 - ∫ t in (1/10:ℝ)..(1/3), chenLoss t := by
  have e : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [e]
  linarith only [Real.log_two_gt_d9, log_four_thirds,log_five_thirds,log_nine_fifths,
      log_seventeen_fourteenths,log_seven_fifths,calibrated_loss_bound]

open Finset RoughSieve

local notation "C₂" => ErdosSeriesLimit.twinPrimeConstant

private theorem tenth_rough_calibrated : ∀ᶠ N : ℕ in atTop,
    (4*Real.log 4-1/10000)*(C₂*((N:ℝ)/(Real.log N)^2)) ≤ ((roughPrimes N).card:ℝ) := by
  filter_upwards [tenth_count_below (b:=4*Real.log 4-1/10000) (by linarith)] with N hN
  apply hN.trans
  rw [count_root_eq 10 N (by decide)]
  exact_mod_cast Finset.card_le_card (show
    (Erdos287SquareDivisors.dyadicPrimes N).filter (fun q => ∀ p : ℕ, p.Prime → p^10 ≤ 2*N → ¬p∣2*q-1) ⊆
    roughPrimes N from by
      intro q hq
      obtain ⟨hband, hrough⟩ := mem_filter.mp hq
      obtain ⟨hband,hlo⟩ := mem_filter.mp hband
      obtain ⟨hib,hprime⟩ := mem_filter.mp hband
      obtain ⟨_,hle⟩ := mem_Icc.mp hib
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hle⟩,hprime⟩,?_⟩
      apply List.all_eq_true.mpr
      intro p hp
      apply decide_eq_true
      have pp := Nat.prime_of_mem_primeFactorsList hp
      have hne : 2*q-1 ≠ 0 := by have := hprime.two_le; omega
      have hd := (Nat.mem_primeFactorsList_iff_dvd hne pp).mp hp
      by_contra! hsmall
      exact hrough p pp hsmall.le hd)


/-- The lower count retains 0.2357 C₂ after all allowances. -/
theorem goodCount_31_200 :
    ∀ᶠ N : ℕ in atTop, (31:ℝ)/200*N/(Real.log N)^2 ≤ (goodCount N:ℝ) := by
  have hp := twin_constant_pos
  have he := squareful_negligible.bound (show 0 < C₂/10000 by positivity)
  filter_upwards [tenth_rough_calibrated,ordinary_divisor_loss (ε:=1/10000) (by norm_num),
    switched_upper_of_caiLu_mean caiLu_mean,he] with N hr hd ht hs
  let u : ℝ := (N : ℝ)/(Real.log N)^2
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
  have hsq : (squarefulCount N : ℝ) ≤ C₂/10000*u := by
    change ‖(squarefulCount N : ℝ)‖ ≤ C₂/10000*‖u‖ at hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (squarefulCount N)),abs_of_nonneg hu] using hs
  have hc : 2 * ((roughPrimes N).card : ℝ) ≤ 2*(goodCount N : ℝ) +
      (distinctLoss N : ℝ) + (tripleCount N : ℝ) + 2*(squarefulCount N : ℝ) := by
    exact_mod_cast chen_count_reduction N
  change (4*Real.log 4-1/10000)*(C₂*u) ≤ _ at hr
  change _ ≤ 2*(ordinaryCoefficient+1/10000)*(C₂*u) at hd
  change _ ≤ 2*(switchedCoefficient+1/200)*(C₂*u) at ht
  have hm := calibrated_chen_margin
  rw [chen_integral_split] at hm
  have prod := mul_le_mul_of_nonneg_right hm (mul_nonneg hp.le hu)
  calc
    _ = 31/200*u := by dsimp [u]; ring
    _ ≤ (2357/10000*C₂)*u :=
      mul_le_mul_of_nonneg_right (by linarith only [twin_constant_lower]) hu
    _ ≤ _ := by linarith only [hr,hd,ht,hsq,hc,prod]

/-- The companion may be a semiprime. No condition on a fixed shift is assumed. -/
theorem dyadic_chen_31_200 :
    ∀ᶠ N : ℕ in atTop, (31:ℝ)/200*N/(Real.log N)^2 ≤
      ((((Ioc (N/2) N).filter fun q => q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧
        ∀ r : ℕ, r.Prime → r ∣ 2*q-1 → (2*(N:ℝ))^(1/10:ℝ) ≤ r)).card : ℝ) := by
  simpa only [goodCount_literal] using goodCount_31_200

end
end Erdos287PrimeTheory.Chen
