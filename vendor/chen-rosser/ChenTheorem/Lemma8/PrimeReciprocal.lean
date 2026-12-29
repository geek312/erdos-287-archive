import Erdos287PrimeTheory.Vendor.RoughNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Prime-reciprocal Abel estimates extracted from the upstream Chen
formalization. The prime harmonic limit is supplied by the campaign's
existing Mertens normalization. -/

open Filter Real
open scoped Classical Interval Topology
namespace Chen

/-- The prime harmonic sum with a real cutoff. -/
noncomputable def primeReciprocalSum (y : ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊y⌋₊ with p.Prime, (p : ℝ)⁻¹

/-- Mertens' theorem for prime reciprocals, in the strong form where the
constant term has a limit.  This is the form needed when subtracting the
values at two endpoints of a fixed power interval. -/
theorem primeReciprocal_mertens :
    Tendsto (fun y : ℝ =>
      primeReciprocalSum y - Real.log (Real.log y)) atTop
      (nhds Mertens.M) := by
  have h := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have h' := h.add_const Mertens.M
  simp only [zero_add] at h'
  apply h'.congr
  intro x
  unfold Mertens.E₂p primeReciprocalSum
  have e : (Finset.Iic ⌊x⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [e]
  simp only [one_div]
  ring

/-- The vanishing error in the prime-reciprocal Mertens theorem. -/
noncomputable def primeReciprocalError (y : ℝ) : ℝ :=
  primeReciprocalSum y - Real.log (Real.log y) -
    Mertens.M

theorem primeReciprocalError_tendsto_zero :
    Tendsto primeReciprocalError atTop (nhds 0) := by
  have hconst : Tendsto (fun _ : ℝ => Mertens.M) atTop
      (nhds Mertens.M) := tendsto_const_nhds
  change Tendsto (fun y : ℝ =>
    primeReciprocalSum y - Real.log (Real.log y) -
      Mertens.M) atTop (nhds 0)
  simpa using primeReciprocal_mertens.sub hconst

theorem eventually_abs_primeReciprocalError_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, |primeReciprocalError y| < ε := by
  have hball := primeReciprocalError_tendsto_zero.eventually
    (Metric.ball_mem_nhds (0 : ℝ) hε)
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hball

/-- The coefficient sequence whose cumulative sum is
`primeReciprocalSum`. -/
noncomputable def primeReciprocalIndicator (n : ℕ) : ℝ :=
  if n.Prime then (n : ℝ)⁻¹ else 0

theorem sum_primeReciprocalIndicator_Icc (y : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, primeReciprocalIndicator n =
      primeReciprocalSum y := by
  unfold primeReciprocalIndicator primeReciprocalSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr
  · ext n
    simp
  · intro n _hn
    rfl

/-- Finite Abel summation for a prime-reciprocal weighted sum. -/
theorem primeReciprocal_abel
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime,
        f p * (p : ℝ)⁻¹ =
      f b * primeReciprocalSum b - f a * primeReciprocalSum a -
        ∫ t in Set.Ioc a b, deriv f t * primeReciprocalSum t := by
  have h := sum_mul_eq_sub_sub_integral_mul
    (c := primeReciprocalIndicator) (f := f) ha hab hf_diff hf_int
  simp_rw [sum_primeReciprocalIndicator_Icc] at h
  rw [← h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  simp only [primeReciprocalIndicator]
  split_ifs <;> ring

/-- Integration by parts for the main term `log log t + B` in Mertens'
theorem. -/
theorem mertens_main_integration_by_parts
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    ∫ t in Set.Ioc a b, f t / (t * Real.log t) =
      f b * (Real.log (Real.log b) + Mertens.M) -
        f a * (Real.log (Real.log a) + Mertens.M) -
          ∫ t in Set.Ioc a b,
            deriv f t *
              (Real.log (Real.log t) + Mertens.M) := by
  let v : ℝ → ℝ := fun t =>
    Real.log (Real.log t) + Mertens.M
  let v' : ℝ → ℝ := fun t => 1 / (t * Real.log t)
  have hv_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    simpa [v, v', one_div, div_eq_mul_inv, mul_comm] using
      ((Real.hasDerivAt_log ht0).log hlog0).add_const
        Mertens.M
  have hf_cont : ContinuousOn f [[a, b]] := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hf_diff t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v [[a, b]] := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hv_deriv t ht).continuousAt.continuousWithinAt
  have hf_interval : IntervalIntegrable (deriv f)
      MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hf_int
  have hv_interval : IntervalIntegrable v' MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    apply ContinuousOn.integrableOn_Icc
    dsimp only [v']
    apply ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (Real.continuousOn_log.mono ?_))
    · intro t ht
      have ht1 : 1 < t := ha.trans_le ht.1
      exact mul_ne_zero (zero_lt_one.trans ht1).ne'
        (Real.log_pos ht1).ne'
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]
  have hparts :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hf_cont hv_cont
      (fun t ht => (hf_diff t (by
        simp only [min_eq_left hab, max_eq_right hab] at ht
        exact ⟨ht.1.le, ht.2.le⟩)).hasDerivAt)
      (fun t ht => hv_deriv t (by
        simp only [min_eq_left hab, max_eq_right hab] at ht
        exact ⟨ht.1.le, ht.2.le⟩))
      hf_interval hv_interval
  simp only [intervalIntegral.integral_of_le hab] at hparts
  simpa only [v, v', div_eq_mul_inv, one_mul] using hparts

/-- Abel summation with the Mertens main term separated from its vanishing
error.  This is the common exact identity behind both partial summations in
the proof of Lemma 8. -/
theorem primeReciprocal_abel_decomposition
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b))
    (hmain_int : MeasureTheory.IntegrableOn (fun t =>
      deriv f t *
        (Real.log (Real.log t) + Mertens.M))
      (Set.Ioc a b))
    (herror_int : MeasureTheory.IntegrableOn (fun t =>
      deriv f t * primeReciprocalError t) (Set.Ioc a b)) :
    ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime,
        f p * (p : ℝ)⁻¹ =
      (∫ t in Set.Ioc a b, f t / (t * Real.log t)) +
        f b * primeReciprocalError b -
          f a * primeReciprocalError a -
            ∫ t in Set.Ioc a b,
              deriv f t * primeReciprocalError t := by
  rw [primeReciprocal_abel (zero_le_one.trans ha.le) hab f hf_diff hf_int]
  have hint :
      (∫ t in Set.Ioc a b, deriv f t * primeReciprocalSum t) =
        (∫ t in Set.Ioc a b,
          deriv f t *
            (Real.log (Real.log t) + Mertens.M)) +
        ∫ t in Set.Ioc a b,
          deriv f t * primeReciprocalError t := by
    rw [← MeasureTheory.integral_add hmain_int herror_int]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    rw [primeReciprocalError]
    ring
  rw [hint, mertens_main_integration_by_parts ha hab f hf_diff hf_int]
  rw [primeReciprocalError, primeReciprocalError]
  ring

/-- Abel summation with the Mertens error separated, with all integrability
conditions discharged from the differentiability and integrability of the
weight.  This is the interface used by both summations in Lemma 8. -/
theorem primeReciprocal_abel_decomposition_auto
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime,
        f p * (p : ℝ)⁻¹ =
      (∫ t in Set.Ioc a b, f t / (t * Real.log t)) +
        f b * primeReciprocalError b -
          f a * primeReciprocalError a -
            ∫ t in Set.Ioc a b,
              deriv f t * primeReciprocalError t := by
  have hmain_cont : ContinuousOn (fun t : ℝ =>
      Real.log (Real.log t) + Mertens.M) (Set.Icc a b) := by
    have hlog : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc a b) :=
      continuousOn_id.log (by
        intro t ht
        exact (zero_lt_one.trans (ha.trans_le ht.1)).ne')
    exact hlog.log (by
      intro t ht
      exact (Real.log_pos (ha.trans_le ht.1)).ne') |>.add continuousOn_const
  have hmain_int : MeasureTheory.IntegrableOn (fun t =>
      deriv f t *
        (Real.log (Real.log t) + Mertens.M))
      (Set.Ioc a b) :=
    (hf_int.mul_continuousOn hmain_cont isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hcum_int : MeasureTheory.IntegrableOn (fun t =>
      deriv f t * primeReciprocalSum t) (Set.Icc a b) := by
    have h := integrableOn_mul_sum_Icc
      (c := primeReciprocalIndicator) (m := 0)
      (a := a) (b := b) (zero_le_one.trans ha.le) hf_int
    simpa only [sum_primeReciprocalIndicator_Icc] using h
  have herror_int : MeasureTheory.IntegrableOn (fun t =>
      deriv f t * primeReciprocalError t) (Set.Ioc a b) := by
    have hsub := hcum_int.sub
      (hf_int.mul_continuousOn hmain_cont isCompact_Icc)
    apply (hsub.mono_set Set.Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro t _ht
    change deriv f t * primeReciprocalSum t -
        deriv f t * (Real.log (Real.log t) + Mertens.M) =
      deriv f t * primeReciprocalError t
    unfold primeReciprocalError
    ring
  exact primeReciprocal_abel_decomposition ha hab f hf_diff hf_int
    hmain_int herror_int

/-- Uniform control of the error terms in Abel summation for a nonnegative
increasing weight. -/
theorem abel_error_le_of_nonneg_deriv
    {a b ε : ℝ} {f f' E : ℝ → ℝ}
    (hab : a ≤ b) (_hε : 0 ≤ ε)
    (hE : ∀ t ∈ Set.Icc a b, |E t| ≤ ε)
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hf' : ∀ t ∈ Set.Ioc a b, 0 ≤ f' t)
    (hf'_int : MeasureTheory.IntegrableOn f' (Set.Ioc a b))
    (hprod_int : MeasureTheory.IntegrableOn (fun t => f' t * E t)
      (Set.Ioc a b))
    (hFTC : (∫ t in Set.Ioc a b, f' t) = f b - f a) :
    f b * E b - f a * E a -
        ∫ t in Set.Ioc a b, f' t * E t ≤
      2 * ε * f b := by
  have hEb : E b ≤ ε :=
    (le_abs_self (E b)).trans (hE b ⟨hab, le_rfl⟩)
  have hEa : -ε ≤ E a := neg_le_of_abs_le (hE a ⟨le_rfl, hab⟩)
  have hleft : f b * E b ≤ f b * ε :=
    mul_le_mul_of_nonneg_left hEb hfb
  have hright : -(f a * E a) ≤ f a * ε := by
    nlinarith [mul_le_mul_of_nonneg_left hEa hfa]
  have hneg_int :
      -(∫ t in Set.Ioc a b, f' t * E t) ≤
        ∫ t in Set.Ioc a b, f' t * ε := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_mono_ae
      hprod_int.neg (hf'_int.mul_const ε)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hEt : -ε ≤ E t := neg_le_of_abs_le
      (hE t ⟨ht.1.le, ht.2⟩)
    change -(f' t * E t) ≤ f' t * ε
    calc
      -(f' t * E t) = f' t * (-E t) := by ring
      _ ≤ f' t * ε :=
        mul_le_mul_of_nonneg_left (by linarith) (hf' t ht)
  rw [MeasureTheory.integral_mul_const, hFTC] at hneg_int
  nlinarith

/-- Uniform control of the error terms in Abel summation for a nonnegative
decreasing weight. -/
theorem abel_error_le_of_nonpos_deriv
    {a b ε : ℝ} {f f' E : ℝ → ℝ}
    (hab : a ≤ b) (_hε : 0 ≤ ε)
    (hE : ∀ t ∈ Set.Icc a b, |E t| ≤ ε)
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hf' : ∀ t ∈ Set.Ioc a b, f' t ≤ 0)
    (hf'_int : MeasureTheory.IntegrableOn f' (Set.Ioc a b))
    (hprod_int : MeasureTheory.IntegrableOn (fun t => f' t * E t)
      (Set.Ioc a b))
    (hFTC : (∫ t in Set.Ioc a b, f' t) = f b - f a) :
    f b * E b - f a * E a -
        ∫ t in Set.Ioc a b, f' t * E t ≤
      2 * ε * f a := by
  have hEb : E b ≤ ε :=
    (le_abs_self (E b)).trans (hE b ⟨hab, le_rfl⟩)
  have hEa : -ε ≤ E a := neg_le_of_abs_le (hE a ⟨le_rfl, hab⟩)
  have hleft : f b * E b ≤ f b * ε :=
    mul_le_mul_of_nonneg_left hEb hfb
  have hright : -(f a * E a) ≤ f a * ε := by
    nlinarith [mul_le_mul_of_nonneg_left hEa hfa]
  have hneg_int :
      -(∫ t in Set.Ioc a b, f' t * E t) ≤
        ∫ t in Set.Ioc a b, -(f' t * ε) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_mono_ae hprod_int.neg
      (hf'_int.mul_const ε).neg
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hEt : E t ≤ ε :=
      (le_abs_self (E t)).trans (hE t ⟨ht.1.le, ht.2⟩)
    change -(f' t * E t) ≤ -(f' t * ε)
    have hmul : f' t * ε ≤ f' t * E t :=
      mul_le_mul_of_nonpos_left hEt (hf' t ht)
    linarith
  rw [MeasureTheory.integral_neg, MeasureTheory.integral_mul_const, hFTC]
    at hneg_int
  nlinarith

/-- Integrability of the Mertens-error term needed in either Abel step. -/
theorem integrableOn_deriv_mul_primeReciprocalError
    {a b : ℝ} (ha : 1 < a) (f : ℝ → ℝ)
    (hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    MeasureTheory.IntegrableOn (fun t =>
      deriv f t * primeReciprocalError t) (Set.Ioc a b) := by
  have hmain_cont : ContinuousOn (fun t : ℝ =>
      Real.log (Real.log t) + Mertens.M) (Set.Icc a b) := by
    have hlog : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc a b) :=
      continuousOn_id.log (by
        intro t ht
        exact (zero_lt_one.trans (ha.trans_le ht.1)).ne')
    exact hlog.log (by
      intro t ht
      exact (Real.log_pos (ha.trans_le ht.1)).ne') |>.add continuousOn_const
  have hcum_int : MeasureTheory.IntegrableOn (fun t =>
      deriv f t * primeReciprocalSum t) (Set.Icc a b) := by
    have h := integrableOn_mul_sum_Icc
      (c := primeReciprocalIndicator) (m := 0)
      (a := a) (b := b) (zero_le_one.trans ha.le) hf_int
    simpa only [sum_primeReciprocalIndicator_Icc] using h
  have hsub := hcum_int.sub
    (hf_int.mul_continuousOn hmain_cont isCompact_Icc)
  apply (hsub.mono_set Set.Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
  intro t _ht
  change deriv f t * primeReciprocalSum t -
      deriv f t * (Real.log (Real.log t) + Mertens.M) =
    deriv f t * primeReciprocalError t
  unfold primeReciprocalError
  ring

noncomputable def chenFirstPrimes (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p =>
    p.Prime ∧ (x : ℝ) ^ (10 : ℝ)⁻¹ < (p : ℝ) ∧
      (p : ℝ) ≤ (x : ℝ) ^ (3 : ℝ)⁻¹

theorem chenFirstPrimes_eq_Ioc {x : ℕ} (hx : 1 ≤ x) :
    chenFirstPrimes x =
      (Finset.Ioc ⌊(x : ℝ) ^ (10 : ℝ)⁻¹⌋₊
        ⌊(x : ℝ) ^ (3 : ℝ)⁻¹⌋₊).filter Nat.Prime := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlo0 : 0 ≤ (x : ℝ) ^ (10 : ℝ)⁻¹ := by positivity
  have hhi0 : 0 ≤ (x : ℝ) ^ (3 : ℝ)⁻¹ := by positivity
  have hhiX : (x : ℝ) ^ (3 : ℝ)⁻¹ ≤ (x : ℝ) :=
    Real.rpow_le_self_of_one_le hxR (by norm_num)
  ext p
  simp only [chenFirstPrimes, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨_hpx, hp, hlo, hhi⟩
    exact ⟨⟨(Nat.floor_lt hlo0).2 hlo,
      (Nat.le_floor_iff hhi0).2 hhi⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hloR : (x : ℝ) ^ (10 : ℝ)⁻¹ < (p : ℝ) :=
      (Nat.floor_lt hlo0).1 hlo
    have hhiR : (p : ℝ) ≤ (x : ℝ) ^ (3 : ℝ)⁻¹ :=
      (Nat.le_floor_iff hhi0).1 hhi
    have hpx : p ≤ x := by exact_mod_cast hhiR.trans hhiX
    exact ⟨Nat.lt_succ_iff.mpr hpx, hp, hloR, hhiR⟩


noncomputable def midPrimes (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p =>
    p.Prime ∧ (x : ℝ) ^ ((1 : ℝ)/10) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ)/3)

noncomputable def normalizedLog (X t : ℝ) : ℝ := Real.log t / Real.log X

end Chen
