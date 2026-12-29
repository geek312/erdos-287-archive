import Erdos287.Scheme10KernelProof

/-!
Strict margins persist under approximation. The normalization of the
sieve estimates must use the moments of the chosen approximant. The
approximating functions need no sharp box or simplex inequalities.
-/
namespace Erdos287.Scheme10KernelStability

open Scheme7 Scheme8 Scheme10Kernel Filter Topology MeasureTheory

/-- The strict inequalities used directly in the site-limit argument. -/
def Margins (m : ℕ) (I J C : ℝ) : Prop :=
  0 < I ∧ 0 < J/I ∧ 76000 < 11*(m:ℝ)*(J/I) ∧
    sieveConstant*C/I < 366644/100000*(J/I)^2

variable {r : ℕ} {I J C : ℕ → ℝ}

theorem margins_eventually (hr : 110000000000 ≤ r)
    (hI : Tendsto I atTop (𝓝 (test (2^r) 0)))
    (hJ : Tendsto J atTop (𝓝 (test (2^r) 1)))
    (hC : Tendsto C atTop (𝓝 (test (2^r) 2))) :
    ∀ᶠ n in atTop, Margins (2^r) (I n) (J n) (C n) := by
  obtain ⟨k⟩ := dyadic_kernel hr
  obtain ⟨hp,hlo,hhi⟩ := kernel_ratios k
  have hq := hJ.div hI k.mass.ne'
  have h₁ := hq.const_mul (11*((2^r : ℕ) : ℝ))
  have h₂ := (hC.const_mul sieveConstant).div hI k.mass.ne'
  have h₃ := (hq.pow 2).const_mul (366644/100000 : ℝ)
  filter_upwards [hI.eventually_const_lt k.mass,hq.eventually_const_lt hp,
    h₁.eventually_const_lt hlo,h₂.eventually_lt h₃ hhi] with n hi hj hl hu
  exact ⟨hi,hj,hl,hu⟩

theorem finite_of_margins {m : ℕ} {i j c : ℝ} {F : ElevenArray m}
    {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (p : Margins m i j c) (h : SieveAsymptotics F w H i j c) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨_,pos,large,small⟩ := p
  have hsites : SiteLimits F w H (j/i) :=
    ⟨pos,large.le,h.1,h.2.1,h.2.2.1,fun g a b ne => h.2.2.2 g a b ne _ small⟩
  obtain ⟨_,supply⟩ := supply_of_limits hsites
  exact finite_of_sieve_supply F supply

/-- A single sufficiently late approximant with its own sieve estimates
suffices. The threshold depends on the moments, not on the sieve weights. -/
theorem eventually_finite_of_approximating_sieve (hr : 110000000000 ≤ r)
    (hI : Tendsto I atTop (𝓝 (test (2^r) 0)))
    (hJ : Tendsto J atTop (𝓝 (test (2^r) 1)))
    (hC : Tendsto C atTop (𝓝 (test (2^r) 2))) :
    ∀ᶠ n in atTop, ∀ (F : ElevenArray (2^r)) (w : ℕ → ℕ → ℝ) (H : ℕ → ℝ),
      SieveAsymptotics F w H (I n) (J n) (C n) →
      {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  filter_upwards [margins_eventually hr hI hJ hC] with n hn
  exact fun _ _ _ h => finite_of_margins hn h

/-- The approximants with sieve estimates can form an arbitrary cofinal
subsequence. There is no uniformity requirement for the asymptotics. -/
theorem finite_of_approximating_sieves (hr : 110000000000 ≤ r)
    (hI : Tendsto I atTop (𝓝 (test (2^r) 0)))
    (hJ : Tendsto J atTop (𝓝 (test (2^r) 1)))
    (hC : Tendsto C atTop (𝓝 (test (2^r) 2)))
    (hs : ∃ᶠ n in atTop, ∃ (F : ElevenArray (2^r)) (w : ℕ → ℕ → ℝ) (H : ℕ → ℝ),
      SieveAsymptotics F w H (I n) (J n) (C n)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨n,⟨F,w,H,h⟩,hn⟩ := (hs.and_eventually (margins_eventually hr hI hJ hC)).exists
  exact finite_of_margins hn h

section Box
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- On a product of finite boxes, with the inner coordinates in Y,
bounded a.e. convergence suffices for the marked moments. The same
statement handles zero marked coordinates using a singleton Y. -/
theorem marked_moment_tendsto {f : ℕ → X → Y → ℝ} {g : X → Y → ℝ}
    (hf : ∀ n, StronglyMeasurable (Function.uncurry (f n)))
    (hb : ∀ n, ∀ᵐ z ∂μ.prod ν, ‖f n z.1 z.2‖ ≤ 1)
    (hl : ∀ᵐ z ∂μ.prod ν, Tendsto (fun n => f n z.1 z.2) atTop (𝓝 (g z.1 z.2))) :
    Tendsto (fun n => ∫ x, (∫ y, f n x y ∂ν)^2 ∂μ)
      atTop (𝓝 (∫ x, (∫ y, g x y ∂ν)^2 ∂μ)) := by
  have hb' (n : ℕ) : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖f n x y‖ ≤ 1 :=
    Measure.ae_ae_of_ae_prod (hb n)
  have h₁ : Integrable (fun _ : Y => (1:ℝ)) ν := integrable_const _
  refine tendsto_integral_of_dominated_convergence
    (fun _ : X => (∫ _ : Y, (1:ℝ) ∂ν)^2) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (((hf n).integral_prod_right (ν := ν)).pow 2).aestronglyMeasurable
  · intro n
    filter_upwards [hb' n] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le h₁ hx) 2
  · filter_upwards [ae_all_iff.mpr hb',Measure.ae_ae_of_ae_prod hl] with x hx hxl
    refine Tendsto.pow (tendsto_integral_of_dominated_convergence
      (fun _ : Y => (1:ℝ)) ?_ h₁ hx hxl) 2
    intro n
    exact ((hf n).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable


private theorem integral_sq_bound (hν : 0 < ν.real Set.univ) {f : Y → ℝ}
    (hf : Integrable f ν) (hf₂ : Integrable (fun y => (f y)^2) ν) :
    (∫ y, f y ∂ν)^2 ≤ ν.real Set.univ * ∫ y, (f y)^2 ∂ν := by
  let m := ν.real Set.univ
  let a := ∫ y, f y ∂ν
  have hs : (∫ y, (2*m*a)*f y ∂ν) ≤ ∫ y, m^2*(f y)^2 + a^2 ∂ν := by
    apply integral_mono (hf.const_mul _) ((hf₂.const_mul _).fun_add (integrable_const _))
    intro y
    change 2*m*a*f y ≤ m^2*(f y)^2 + a^2
    nlinarith only [sq_nonneg (m*f y-a)]
  rw [integral_add (hf₂.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul] at hs
  change 2*m*a*a ≤ m^2*(∫ y, (f y)^2 ∂ν) + m*a^2 at hs
  change a^2 ≤ m * ∫ y, (f y)^2 ∂ν
  apply le_of_mul_le_mul_left _ (show 0 < m from hν)
  linarith only [hs]

/-- Squared operator bound for integration over the marked coordinates.
Applied to the difference of two tests, this controls the L² error after
integrating out the inner box by its volume times the original squared error. -/
theorem inner_error_sq (hν : 0 < ν.real Set.univ) {d : X × Y → ℝ}
    (hd : Integrable d (μ.prod ν))
    (hd₂ : Integrable (fun z => (d z)^2) (μ.prod ν)) :
    (∫ x, (∫ y, d (x,y) ∂ν)^2 ∂μ) ≤
      ν.real Set.univ * ∫ z, (d z)^2 ∂μ.prod ν := by
  rw [integral_prod _ hd₂, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hd₂.integral_prod_left.const_mul _) ?_
  filter_upwards [hd.prod_right_ae, hd₂.prod_right_ae] with x hx hx₂
  exact integral_sq_bound hν hx hx₂

/-- In particular, if the full squared errors tend to zero then so do the
squared errors after integration over the marked coordinates. -/
theorem inner_error_tendsto (hν : 0 < ν.real Set.univ) {d : ℕ → X × Y → ℝ}
    (hd : ∀ n, Integrable (d n) (μ.prod ν))
    (hd₂ : ∀ n, Integrable (fun z => (d n z)^2) (μ.prod ν))
    (hlim : Tendsto (fun n => ∫ z, (d n z)^2 ∂μ.prod ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (∫ y, d n (x,y) ∂ν)^2 ∂μ) atTop (𝓝 0) := by
  have hu := hlim.const_mul (ν.real Set.univ)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => integral_nonneg (fun _ => sq_nonneg _))
    (Eventually.of_forall fun n => inner_error_sq hν (hd n) (hd₂ n))

end Box

end Erdos287.Scheme10KernelStability
