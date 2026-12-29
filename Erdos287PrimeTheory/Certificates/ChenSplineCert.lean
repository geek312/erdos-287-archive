import Erdos287PrimeTheory.Certificates.ChenSplineData

/-! A finite upper sum for the Chen switching simplex at u=10, v=3.
All coefficients are rational. The cell proof is independent of GPU arithmetic. -/
namespace Erdos287PrimeTheory.Chen
open MeasureTheory Set

/-- Constant non-increasing spline on the charged band [1/10,1/3). -/
noncomputable def spline (_ : ℝ) : ℝ := 1 / 2

theorem spline_admissible {low high : ℕ} (hr : 3 ≤ low + high) (hh : high ≤ 2)
    (h : ¬ (low = 1 ∧ high = 2)) : 1 ≤ (low : ℝ) * spline 0 := by
  have : 2 ≤ low := by omega
  unfold spline
  have h₂ : (2 : ℝ) ≤ low := by exact_mod_cast this
  linarith

noncomputable def major (t : ℝ) : ℝ :=
  (1 + (max 0 (2 - 10*t))^2 / 4) / (t * (1/2 - t)) +
  (1/3 - t) / (t * (1/3) * (2/3 - t))

/-- The exact switched triangle is b≤s≤(1-t)/2. -/
theorem simplex_slice (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (1/3)) :
    (∫ s in (1/3 : ℝ)..(1-t)/2, 2 / (t*s*(1-t-s))) ≤
        (1/3-t)/(t*(1/3)*(2/3-t)) := by
  have h0 : (0 : ℝ) < t := by linarith [ht.1]
  have he : (1/3 : ℝ) ≤ (1-t)/2 := by linarith [ht.2]
  have hden : ∀ s ∈ Icc (1/3 : ℝ) ((1-t)/2), 0 < t*s*(1-t-s) := by
    intro s hs
    have h1 : 0 < s := by linarith [hs.1]
    have h2 : 0 < 1-t-s := by linarith [hs.1,hs.2]
    positivity
  have hi : IntervalIntegrable (fun s : ℝ => 2/(t*s*(1-t-s))) volume (1/3) ((1-t)/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he]
    exact continuousOn_const.div (by fun_prop) (fun s hs => (hden s hs).ne')
  have hd0 : 0 < 2/3-t := by linarith [ht.2]
  have hd : 0 < t*(1/3)*(2/3-t) := by positivity
  calc
    _ ≤ ∫ _s in (1/3 : ℝ)..(1-t)/2, 2/(t*(1/3)*(2/3-t)) := by
      apply intervalIntegral.integral_mono_on he hi intervalIntegrable_const
      intro s hs
      apply div_le_div_of_nonneg_left (by norm_num) hd
      have hprod : (1/3 : ℝ)*(2/3-t) ≤ s*(1-t-s) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (show 0 ≤ 2/3-t-s by linarith [hs.1,hs.2])]
      nlinarith [mul_le_mul_of_nonneg_left hprod h0.le]
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring

private def grid (i : ℕ) : ℚ := 1/10 + 7*(i : ℚ)/1920

private def height (i : ℕ) : ℚ :=
  let l := grid i
  let r := grid (i+1)
  (1+(max 0 (2-10*l))^2/4)/(l*(1/2-r)) +
  (1/3-l)/(l*(1/3)*(2/3-r))

private theorem upperSum : (∑ i ∈ Finset.range 64, (7/1920 : ℚ)*height i) ≤ 547/100 := by
  decide +kernel

private theorem cell {l r t : ℝ} (ha : 1/10 ≤ l) (hb : r ≤ 1/3)
    (hl : l ≤ t) (hr : t ≤ r) :
    major t ≤
      (1+(max 0 (2-10*l))^2/4)/(l*(1/2-r)) +
      (1/3-l)/(l*(1/3)*(2/3-r)) := by
  have lpos : 0 < l := by linarith
  have tpos : 0 < t := lt_of_lt_of_le lpos hl
  have rhalf : 0 < 1/2-r := by linarith
  have rthird : 0 < 2/3-r := by linarith
  have bound : max 0 (2-10*t) ≤ max 0 (2-10*l) :=
    max_le_max_left _ (by linarith)
  unfold major
  apply add_le_add
  · apply div_le_div₀
    · positivity
    · gcongr
    · positivity
    · gcongr
  · apply div_le_div₀
    · linarith
    · linarith
    · positivity
    · gcongr

/-- A kernel-checked conservative integral margin. The GPU's finer two-dimensional
enclosure is independently reproducible in Python. -/
theorem analytic_margin :
    (7/100 : ℝ) ≤ 4 * Real.log 4 - ∫ t in (1/10 : ℝ)..(1/3), major t := by
  let g : ℕ → ℝ := fun k => (grid k : ℝ)
  have gr (k : ℕ) : g k = 1/10 + 7*(k : ℝ)/1920 := by simp [g, grid]
  have step (i : ℕ) : g (i+1) - g i = 7/1920 := by rw [gr, gr]; push_cast; ring
  have g0 : g 0 = 1/10 := by norm_num [gr]
  have g64 : g 64 = 1/3 := by norm_num [gr]
  have gb (i : ℕ) (hi : i < 64) : 1/10 ≤ g i ∧ g (i+1) ≤ 1/3 := by
    have hh : (i : ℝ) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
    rw [gr, gr]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have cont (i : ℕ) (hi : i < 64) : IntervalIntegrable major volume (g i) (g (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [step i])]
    have hb := gb i hi
    have h1 (x) (hx : x ∈ Icc (g i) (g (i+1))) : x ≠ 0 := by linarith [hx.1,hb.1]
    have h2 (x) (hx : x ∈ Icc (g i) (g (i+1))) : 1/2-x ≠ 0 := by linarith [hx.2,hb.2]
    have h3 (x) (hx : x ∈ Icc (g i) (g (i+1))) : 2/3-x ≠ 0 := by linarith [hx.2,hb.2]
    unfold major
    apply ContinuousOn.add
    · exact (by fun_prop : ContinuousOn _ _).div (by fun_prop)
        (fun x hx => mul_ne_zero (h1 x hx) (h2 x hx))
    · exact (by fun_prop : ContinuousOn _ _).div (by fun_prop)
        (fun x hx => mul_ne_zero (mul_ne_zero (h1 x hx) (by norm_num)) (h3 x hx))
  have each (i : ℕ) (hi : i < 64) :
      (∫ t in g i..g (i+1), major t) ≤ 7/1920*(height i : ℝ) := by
    calc
      _ ≤ ∫ _t in g i..g (i+1), (height i : ℝ) := by
        apply intervalIntegral.integral_mono_on (by linarith [step i]) (cont i hi) intervalIntegrable_const
        intro t ht
        have := cell (gb i hi).1 (gb i hi).2 ht.1 ht.2
        simpa [height, g] using this
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, step]
  have us : (∑ i ∈ Finset.range 64, (7/1920 : ℝ)*(height i : ℝ)) ≤ 547/100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr upperSum
    push_cast at h
    exact h
  have hm := (Finset.sum_le_sum (s := Finset.range 64)
    (fun i hi => each i (Finset.mem_range.mp hi))).trans us
  rw [intervalIntegral.sum_integral_adjacent_intervals cont, g0, g64] at hm
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]


/-- Linear-sieve correction on the branch 3 ≤ s ≤ 4. The variable x is s-3.
The positive part only extends the integrand continuously to the whole line. -/
noncomputable def jKernel (x : ℝ) : ℝ := Real.log (1+max 0 x)/(2+max 0 x)
noncomputable def jCorrection (v : ℝ) : ℝ := ∫ x in (0 : ℝ)..max 0 v, jKernel x

theorem jContinuous : Continuous jKernel := by
  unfold jKernel
  apply Continuous.div
  · apply Continuous.log (by fun_prop)
    intro x
    linarith [le_max_left 0 x]
  · fun_prop
  · intro x
    linarith [le_max_left 0 x]

theorem jCorrection_le (v : ℝ) : jCorrection v ≤ (max 0 v)^2/4 := by
  let z := max 0 v
  have hz : 0 ≤ z := le_max_left .. 
  calc
    jCorrection v ≤ ∫ x in (0 : ℝ)..z, x/2 := by
      apply intervalIntegral.integral_mono_on hz (jContinuous.intervalIntegrable ..)
        ((by fun_prop : Continuous (fun x : ℝ => x/2)).intervalIntegrable ..)
      intro x hx
      simp only [jKernel, max_eq_right hx.1]
      apply (div_le_iff₀ (by linarith [hx.1] : 0 < 2+x)).mpr
      nlinarith [Real.log_le_sub_one_of_pos (by linarith [hx.1] : 0 < 1+x),sq_nonneg x]
    _ = _ := by rw [intervalIntegral.integral_div,integral_id]; dsimp [z]; ring

/-- Both losses in the unintegrated switching model, including the exact triangular
kernel and the F(s) correction. -/
noncomputable def chenLoss (t : ℝ) : ℝ :=
  (1 + jCorrection (2-10*t))/(t*(1/2-t)) +
  ∫ s in (1/3 : ℝ)..(1-t)/2, 2/(t*s*(1-t-s))

private theorem loss_le_major (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (1/3)) :
    chenLoss t ≤ major t := by
  unfold chenLoss major
  apply add_le_add _ (simplex_slice t ht)
  have hp : 0 < t := by linarith [ht.1]
  have hh : 0 < 1/2-t := by linarith [ht.2]
  gcongr
  exact jCorrection_le _

theorem lossContinuous : ContinuousOn chenLoss (Icc (1/10 : ℝ) (1/3)) := by
  have jc : Continuous jCorrection := by
    unfold jCorrection
    exact (intervalIntegral.continuous_primitive (fun a b => jContinuous.intervalIntegrable a b) 0).comp
      (by fun_prop)
  let f : ℝ → ℝ → ℝ := fun t s => 2/max (1/100) (t*s*(1-t-s))
  have fc : Continuous f.uncurry := by
    change Continuous (fun p : ℝ × ℝ => 2 / max (1/100) (p.1*p.2*(1-p.1-p.2)))
    apply Continuous.div continuous_const (by fun_prop)
    intro p
    linarith [le_max_left (1/100 : ℝ) (p.1*p.2*(1-p.1-p.2))]
  have sc : Continuous (fun t : ℝ => ∫ s in (1/3 : ℝ)..(1-t)/2, f t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous fc (by fun_prop)
  unfold chenLoss
  apply ContinuousOn.add
  · apply ContinuousOn.div
    · exact (continuous_const.add (jc.comp (by fun_prop))).continuousOn
    · fun_prop
    · intro t ht
      have hp : 0 < t := by linarith [ht.1]
      have hh : 0 < 1/2-t := by linarith [ht.2]
      positivity
  · apply sc.continuousOn.congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith [ht.2])] at hs
    have hmin : (1/100 : ℝ) ≤ t*s*(1-t-s) := by
      have hh : 1/3 ≤ 1-t-s := by linarith [ht.2,hs.2]
      calc
        (1/100 : ℝ) ≤ 1/10*(1/3)*(1/3) := by norm_num
        _ ≤ _ := by
          have ht0 : 0 ≤ t := by linarith [ht.1]
          have hs0 : 0 ≤ s := by linarith [hs.1]
          gcongr <;> first | assumption | exact ht.1 | exact hs.1
    change 2 / _ = 2 / max (1/100) _
    rw [max_eq_right hmin]

/-- Positive normalized margin for the actual continuous two-loss functional.
The omitted lower-sieve correction K is nonnegative. -/
theorem chen_model_margin :
    (7/100 : ℝ) ≤ 4*Real.log 4 - ∫ t in (1/10 : ℝ)..(1/3), chenLoss t := by
  have hi : IntervalIntegrable chenLoss volume (1/10) (1/3) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (by norm_num : (1/10 : ℝ) ≤ 1/3)] using lossContinuous
  have hj : IntervalIntegrable major volume (1/10) (1/3) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    unfold major
    apply ContinuousOn.add
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact mul_ne_zero (mul_ne_zero (by linarith [hx.1]) (by norm_num)) (by linarith [hx.2])
  linarith [analytic_margin, intervalIntegral.integral_mono_on (by norm_num) hi hj loss_le_major]


/-- The handwritten model uses the spline and lower log bound exported by the
optimizer. The generated ceiling totals themselves are replayed in rational arithmetic. -/
theorem spline_matches_generated (t : ℚ) : spline (t : ℝ) = (Generated.psi t : ℝ) := by
  norm_num [spline,Generated.psi,Generated.slope]

theorem generated_lower_le : (Generated.lower : ℝ) ≤ 4*Real.log 4 := by
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  norm_num [Generated.lower]
  linarith [Real.log_two_gt_d9]

/-- Rectangular upper envelope for the switched kernel on a strip of the transformed
simplex. Integrating the right side over the strip gives its rational cell bound. -/
theorem switched_cell_majorant {l r t y j k : ℝ}
    (hl : 1/10 ≤ l) (ht : l ≤ t) (hr : t ≤ r) (hb : r ≤ 1/3)
    (h0 : 0 ≤ j) (hj : j ≤ y) (hk : y ≤ k) (h1 : k ≤ 1) :
    (1/3-t) / (t*(1/3+(1/3-t)*y/2)*(2/3-t-(1/3-t)*y/2)) ≤
      (1/3-l) / (l*(1/3+(1/3-r)*j/2)*(2/3-r-(1/3-r)*k/2)) := by
  have hc : 0 ≤ 1/3-r := by linarith
  have hy : 0 ≤ y := h0.trans hj
  have hlp : 0 < l := by linarith
  have htp : 0 < t := by linarith
  have ha : 0 ≤ 1/3-t := by linarith
  have low : 1/3+(1/3-r)*j/2 ≤ 1/3+(1/3-t)*y/2 := by gcongr
  have remn : 2/3-r-(1/3-r)*k/2 ≤ 2/3-t-(1/3-t)*y/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1-y/2 by linarith),
      mul_nonneg hc (sub_nonneg.mpr hk)]
  have rp : 0 < 2/3-r-(1/3-r)*k/2 := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h1)]
  apply div_le_div₀
  · linarith
  · linarith
  · positivity
  · gcongr

/-- Endpoint minimum for the concave quadratic in the linear-sieve cell bound. -/
theorem linear_cell_denominator {l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r) :
    min (l*(1/2-l)) (r*(1/2-r)) ≤ t*(1/2-t) := by
  by_cases h : t ≤ 1/4
  · apply (min_le_left ..).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1/2-l-t by linarith)]
  · apply (min_le_right ..).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+t-1/2 by linarith)]

end Erdos287PrimeTheory.Chen
