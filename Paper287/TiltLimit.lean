import Paper287.Transfer
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact finite tilts from the order-zero pressure limit

The strict minimum of the limiting tilted entropy gives two strict secant
inequalities on every fixed interval around it. The mean value theorem
then brackets the finite target, even without convergence of derivatives.
-/

noncomputable section

namespace Paper287.TiltLimit

open Finset Filter Topology Real Paper287.Chains Paper287.Pressure

private theorem mean_zero_if_no_site {S : Finset ℕ} {M : ℕ}
    (h : ¬ ∃ n ∈ S, 0 < n) (x : ℝ) : mean S M x = 0 := by
  have hz : ∀ D ∈ deletions S, mass D = 0 := by
    intro D hD
    apply sum_eq_zero
    intro n hn
    have zero : n = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      h ⟨n,(mem_deletions.mp hD).1 hn,hpos⟩
    simp [zero]
  unfold mean moment
  rw [sum_eq_zero (fun D hD => by rw [hz D hD,mul_zero]), zero_div]

/-- A strict two-sided comparison at any interior parameter forces a
unique finite tilt, lying inside the interval. The uniqueness is global. -/
theorem bracket {S : Finset ℕ} {M : ℕ} {a x b y : ℝ} (hm : 0 < M)
    (xl : x < b) (yr : b < y)
    (left : pressure S M b + b*a < pressure S M x + x*a)
    (right : pressure S M b + b*a < pressure S M y + y*a) :
    ∃ t : ℝ, x < t ∧ t < y ∧ mean S M t = a ∧ ∀ u, mean S M u = a → u = t := by
  let f := fun z => pressure S M z + z*a
  let g := fun z => -mean S M z + a
  have deriv : ∀ z, HasDerivAt f (g z) z := by
    intro z
    simpa only [one_mul] using
      (pressure_deriv S M z hm).fun_add ((hasDerivAt_id' z).mul_const a)
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (deriv z).continuousAt
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope f g xl cont.continuousOn (fun z _ => deriv z)
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope f g yr cont.continuousOn (fun z _ => deriv z)
  have neg : g u < 0 := du.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr left) (sub_pos.mpr xl))
  have pos : 0 < g v := dv.symm ▸ div_pos (sub_pos.mpr right) (sub_pos.mpr yr)
  unfold g at neg pos
  have hu' : a < mean S M u := by linarith
  have hv' : mean S M v < a := by linarith
  have nonzero : ∃ n ∈ S, 0 < n := by
    by_contra h
    rw [mean_zero_if_no_site h] at hu' hv'
    exact (lt_asymm hu' hv')
  have cm : Continuous (mean S M) := continuous_iff_continuousAt.mpr fun z =>
    (mean_deriv S M z).continuousAt
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (hu.2.trans hv.1).le cm.continuousOn
    (show a ∈ Set.Icc (mean S M v) (mean S M u) from ⟨hv'.le,hu'.le⟩)
  exact ⟨t,hu.1.trans_le ht.1,ht.2.trans_lt hv.2,eq,
    fun w hw => (mean_strictAnti S M hm nonzero).injective (hw.trans eq.symm)⟩

/-- Pointwise convergence suffices for each fixed bracket. -/
theorem eventual_bracket {S : ℕ → Finset ℕ} {a : ℕ → ℝ} {P : ℝ → ℝ} {α b : ℝ}
    (limit : ∀ z, Tendsto (fun M => pressure (S M) M z) atTop (𝓝 (P z)))
    (targets : Tendsto a atTop (𝓝 α))
    (strict : ∀ z : ℝ, z ≠ b → P b + b*α < P z + z*α)
    {x y : ℝ} (xl : x < b) (yr : b < y) :
    ∀ᶠ M in atTop, ∃ t : ℝ, x < t ∧ t < y ∧ mean (S M) M t = a M ∧
      ∀ u, mean (S M) M u = a M → u = t := by
  have conv := fun z => (limit z).add (targets.const_mul z)
  filter_upwards [eventually_gt_atTop 0, (conv b).eventually_lt (conv x) (strict x xl.ne),
    (conv b).eventually_lt (conv y) (strict y yr.ne')] with M hm hl hr
  exact bracket hm xl yr hl hr

/-- Existence and eventual uniqueness of the exact finite tilt. -/
theorem eventual_unique {S : ℕ → Finset ℕ} {a : ℕ → ℝ} {P : ℝ → ℝ} {α b : ℝ}
    (limit : ∀ z, Tendsto (fun M => pressure (S M) M z) atTop (𝓝 (P z)))
    (targets : Tendsto a atTop (𝓝 α))
    (strict : ∀ z : ℝ, z ≠ b → P b + b*α < P z + z*α) :
    ∀ᶠ M in atTop, ∃! t : ℝ, mean (S M) M t = a M := by
  filter_upwards [eventual_bracket limit targets strict
    (show b-1 < b by linarith) (show b < b+1 by linarith)] with M h
  obtain ⟨t,_,_,eq,uniq⟩ := h
  exact ⟨t,eq,uniq⟩

/-- Convergence holds for every sequence of exact tilts at all large M. -/
theorem tilt_tendsto {S : ℕ → Finset ℕ} {a t : ℕ → ℝ} {P : ℝ → ℝ} {α b : ℝ}
    (limit : ∀ z, Tendsto (fun M => pressure (S M) M z) atTop (𝓝 (P z)))
    (targets : Tendsto a atTop (𝓝 α))
    (strict : ∀ z : ℝ, z ≠ b → P b + b*α < P z + z*α)
    (eq : ∀ᶠ M in atTop, mean (S M) M (t M) = a M) : Tendsto t atTop (𝓝 b) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    filter_upwards [eventual_bracket limit targets strict hx (show b < b+1 by linarith),eq]
      with M h he
    obtain ⟨u,lo,_,_,uniq⟩ := h
    rwa [uniq _ he]
  · intro y hy
    filter_upwards [eventual_bracket limit targets strict (show b-1 < b by linarith) hy,eq]
      with M h he
    obtain ⟨u,_,hi,_,uniq⟩ := h
    rwa [uniq _ he]

/-- The finite tilt follows the minimizer of the limiting objective. -/
theorem exact_tilts {S : ℕ → Finset ℕ} {a : ℕ → ℝ} {P : ℝ → ℝ} {α b : ℝ}
    (limit : ∀ z, Tendsto (fun M => pressure (S M) M z) atTop (𝓝 (P z)))
    (targets : Tendsto a atTop (𝓝 α))
    (strict : ∀ z : ℝ, z ≠ b → P b + b*α < P z + z*α) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 b) ∧ ∀ᶠ M in atTop, mean (S M) M (t M) = a M := by
  let t := fun M => Classical.epsilon (fun z => mean (S M) M z = a M)
  have eq : ∀ᶠ M in atTop, mean (S M) M (t M) = a M :=
    (eventual_unique limit targets strict).mono fun _ h => Classical.epsilon_spec h.exists
  exact ⟨t,tilt_tendsto limit targets strict eq,eq⟩

/-- Dimer specialization. Only convergence of the finite pressure values
is used here. The strict minimum is treated below for the paper's range. -/
theorem paper_tilt {ρ b : ℝ} (hρ : 1 < ρ) (F : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (sparse : Tendsto (fun M : ℕ => ((F M).card : ℝ) / M) atTop (𝓝 0))
    (targets : Tendsto a atTop (𝓝 (log ρ - 1)))
    (strict : ∀ z : ℝ, z ≠ b → Transfer.entropy ρ b < Transfer.entropy ρ z) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 b) ∧
      ∀ᶠ M in atTop, mean (Ioc (Rounded.lower ρ M) M \ F M) M (t M) = a M := by
  have hp : 0 < ρ := by linarith
  exact exact_tilts (P := Thermodynamic.limit ρ⁻¹)
    (fun z => Thermodynamic.pressure_limit (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hρ)
      z (Rounded.lower ρ) (Transfer.lower_ratio hρ) F sparse) targets strict

/-- The paper's target after freezing B and reserving half the smooth mass. -/
def target (ρ : ℝ) (B : ℕ → Finset ℕ) (H : ℕ → ℚ) (M : ℕ) : ℝ :=
  (Transfer.W M (Rounded.paperX M) (Rounded.paperY M)
    (Ioc (Rounded.lower ρ M) M \ B M) : ℝ) - 1 - H M / 2

/-- Total cost of forbidden sites and grid rounding. No information on
the distribution of the sites within the interval is needed. -/
theorem cost_bound {ρ : ℝ} (hρ : 1 < ρ) {M X Y : ℕ} (hM : 0 < M)
    {B F : Finset ℕ} (sub : B ⊆ F) :
    let I := Ioc (Rounded.lower ρ M) M
    0 ≤ Rounded.mass I - Transfer.W M X Y (I \ B) ∧
    Rounded.mass I - Transfer.W M X Y (I \ B) ≤
      ((F.card : ℝ) / M) * ρ + (M : ℝ) / Rounded.oddLcm Y := by
  intro I
  have hr : 0 < ρ := by linarith
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have split : mass (I \ B) = mass I - mass (I ∩ B) := by
    have diff : I \ B = I \ (I ∩ B) := by ext n; simp
    unfold mass
    rw [diff, sum_sdiff_eq_sub inter_subset_left]
  have bound : mass (I ∩ B) ≤ ((F.card : ℝ) / M) * ρ := by
    calc
      _ ≤ ∑ _n ∈ I ∩ B, ρ / M := by
        apply sum_le_sum
        intro n hn
        have lo := (mem_Ioc.mp (mem_inter.mp hn).1).1
        have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h : (M : ℝ) / ρ < n := lt_of_lt_of_le (Nat.lt_floor_add_one _)
          (by exact_mod_cast (show ⌊(M : ℝ) / ρ⌋₊ + 1 ≤ n from lo))
        rw [div_le_div_iff₀ npos hm,one_mul,mul_comm ρ]
        exact ((div_lt_iff₀ hr).mp h).le
      _ = ((I ∩ B).card : ℝ) / M * ρ := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        have hc : (I ∩ B).card ≤ F.card := card_le_card (inter_subset_right.trans sub)
        gcongr
  have inc : I \ B ⊆ Icc 1 M := by
    intro n hn
    have := mem_Ioc.mp (mem_sdiff.mp hn).1
    exact mem_Icc.mpr (by omega)
  obtain ⟨lo,hi⟩ := Transfer.rounding_cost (X := X) (Y := Y) inc
  have nn : 0 ≤ mass (I ∩ B) := sum_nonneg fun _ _ => by positivity
  rw [Transfer.mass_eq]
  constructor <;> linarith only [lo,hi,nn,bound,split]

/-- The exact target in Step 2 converges to log ρ - 1. -/
theorem target_tendsto {ρ : ℝ} (hρ : 1 < ρ) (F B : ℕ → Finset ℕ) (H : ℕ → ℚ)
    (sparse : Tendsto (fun M : ℕ => ((F M).card : ℝ) / M) atTop (𝓝 0))
    (sub : ∀ᶠ M in atTop, B M ⊆ F M)
    (shrinks : Tendsto (fun M => (H M : ℝ)) atTop (𝓝 0)) :
    Tendsto (target ρ B H) atTop (𝓝 (log ρ - 1)) := by
  have error := (sparse.mul_const ρ).add Rounded.paper_grid
  rw [zero_mul,zero_add] at error
  have cost : Tendsto (fun M => Rounded.mass (Ioc (Rounded.lower ρ M) M) -
      Transfer.W M (Rounded.paperX M) (Rounded.paperY M) (Ioc (Rounded.lower ρ M) M \ B M))
      atTop (𝓝 0) := by
    have h := (sub.and (eventually_gt_atTop 0)).mono fun M h =>
      cost_bound (X := Rounded.paperX M) (Y := Rounded.paperY M) hρ h.2 h.1
    exact squeeze_zero' (h.mono fun _ e => e.1) (h.mono fun _ e => e.2) error
  have h := (((Rounded.mass_tendsto hρ).sub cost).sub_const 1).sub (shrinks.div_const 2)
  unfold target
  simpa only [sub_sub_cancel,zero_div,sub_zero] using h

/-- Exact solution of the finite mean equation for the actual rounded
target, without an a priori range condition on the target. -/
theorem reservoir_tilt {ρ b : ℝ} (hρ : 1 < ρ) (F B : ℕ → Finset ℕ) (H : ℕ → ℚ)
    (sparse : Tendsto (fun M : ℕ => ((F M).card : ℝ) / M) atTop (𝓝 0))
    (sub : ∀ᶠ M in atTop, B M ⊆ F M)
    (shrinks : Tendsto (fun M => (H M : ℝ)) atTop (𝓝 0))
    (strict : ∀ z : ℝ, z ≠ b → Transfer.entropy ρ b < Transfer.entropy ρ z) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 b) ∧
      ∀ᶠ M in atTop, mean (Ioc (Rounded.lower ρ M) M \ F M) M (t M) = target ρ B H M :=
  paper_tilt hρ F _ sparse (target_tendsto hρ F B H sparse sub shrinks) strict

open MeasureTheory Paper287.Thermodynamic

/-- First and second derivatives of the logarithmic Perron eigenvalue. -/
def slopeDensity (b x : ℝ) : ℝ := ((√(1 + 4*exp (-b/x)))⁻¹ - 1) / (2*x)

def curvature (b x : ℝ) : ℝ := exp (-b/x) / ((√(1 + 4*exp (-b/x)))^3 * x^2)

private theorem sqrt_deriv (b x : ℝ) :
    HasDerivAt (fun z => √(1 + 4*exp (-z/x)))
      ((4 * (exp (-b/x) * (-1/x))) / (2*√(1+4*exp (-b/x)))) b := by
  exact (((((hasDerivAt_id' b).neg.div_const x).exp.const_mul 4).const_add 1).sqrt
    (by dsimp; positivity))

theorem density_deriv (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => density z x) (slopeDensity b x) b := by
  have h := (((sqrt_deriv b x).const_add 1).div_const 2).log
    (by dsimp; positivity)
  unfold density mu slopeDensity
  convert h using 1
  have he := Real.sq_sqrt (show 0 ≤ 1 + 4*exp (-b/x) by positivity)
  have hr : 0 < √(1 + 4*exp (-b/x)) := by positivity
  field_simp
  simp only [neg_div] at he
  linarith only [he]

theorem slope_deriv (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => slopeDensity z x) (curvature b x) b := by
  have hr : 0 < √(1 + 4*exp (-b/x)) := by positivity
  have h := (((sqrt_deriv b x).inv hr.ne').sub_const 1).div_const (2*x)
  unfold slopeDensity curvature
  convert h using 1
  all_goals first | rfl | (field_simp; ring)

private theorem density_cont {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ContinuousOn (density b) (Set.Icc c 1) := by
  intro x hx
  have h : 0 < x := hc.trans_le hx.1
  apply ContinuousAt.continuousWithinAt
  unfold density mu
  fun_prop (disch := positivity)

private theorem slope_cont {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ContinuousOn (slopeDensity b) (Set.Icc c 1) := by
  intro x hx
  have h : 0 < x := hc.trans_le hx.1
  apply ContinuousAt.continuousWithinAt
  unfold slopeDensity
  fun_prop (disch := positivity)

private theorem curvature_cont {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ContinuousOn (curvature b) (Set.Icc c 1) := by
  intro x hx
  have h : 0 < x := hc.trans_le hx.1
  apply ContinuousAt.continuousWithinAt
  unfold curvature
  fun_prop (disch := positivity)

private theorem slope_bound {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) (b : ℝ) :
    ‖slopeDensity b x‖ ≤ 1 / (2*c) := by
  have hx' := hc.trans_le hx
  have hs := Real.one_le_sqrt.mpr (show 1 ≤ 1 + 4*exp (-b/x) by
    linarith only [exp_pos (-b/x)])
  have hi := inv_le_one_of_one_le₀ hs
  rw [Real.norm_eq_abs, slopeDensity,abs_div,abs_of_pos (by positivity : 0 < 2*x)]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [abs_le]
  constructor <;> linarith only [hi,show 0 ≤ (√(1+4*exp (-b/x)))⁻¹ by positivity]

private theorem curvature_bound {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) (b : ℝ) :
    ‖curvature b x‖ ≤ 1 / c^2 := by
  have hx' := hc.trans_le hx
  let r := √(1 + 4*exp (-b/x))
  have hs : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith only [exp_pos (-b/x)])
  have hr : r^2 = 1 + 4*exp (-b/x) := Real.sq_sqrt (by positivity)
  have hpow : exp (-b/x) ≤ r^3 := by
    calc
      _ ≤ r^2 := by linarith only [hr,exp_pos (-b/x)]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  rw [Real.norm_eq_abs,curvature,abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul hpow (pow_le_pow_left₀ hc.le hx 2) (sq_nonneg _) (by positivity)

private theorem integral_deriv {c K : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {f g : ℝ → ℝ → ℝ} (hf : ∀ z, ContinuousOn (f z) (Set.Icc c 1))
    (hg : ∀ z, ContinuousOn (g z) (Set.Icc c 1))
    (bound : ∀ x, c ≤ x → ∀ z, ‖g z x‖ ≤ K)
    (diff : ∀ z x, 0 < x → HasDerivAt (fun t => f t x) (g z x) z) (b : ℝ) :
    HasDerivAt (fun z => ∫ x in c..1, f z x) (∫ x in c..1, g b x) b := by
  have int (z) : IntervalIntegrable (f z) volume c 1 :=
    (hf z).intervalIntegrable_of_Icc hc1
  have int' : IntervalIntegrable (g b) volume c 1 :=
    (hg b).intervalIntegrable_of_Icc hc1
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => K) (s := Set.univ) univ_mem
    (Eventually.of_forall fun z => (intervalIntegrable_iff.mp (int z)).aestronglyMeasurable)
    (int b) (intervalIntegrable_iff.mp int').aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · rw [Set.uIoc_of_le hc1]
    exact Eventually.of_forall fun x hx z _ => bound x hx.1.le z
  · rw [Set.uIoc_of_le hc1]
    exact Eventually.of_forall fun x hx z _ => diff z x (hc.trans hx.1)

theorem limit_deriv {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    HasDerivAt (limit c) (∫ x in c..1, slopeDensity b x) b :=
  integral_deriv hc hc1 (density_cont hc) (slope_cont hc)
    (fun _ hx => slope_bound hc hx) (fun z _ hx => density_deriv z hx) b

/-- The integral and strict positivity of P'' in Proposition 4.2. -/
theorem limit_second {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (b : ℝ) :
    deriv (deriv (limit c)) b = (∫ x in c..1, curvature b x) ∧
    0 < deriv (deriv (limit c)) b := by
  have e : deriv (limit c) = fun z => ∫ x in c..1, slopeDensity z x :=
    funext fun z => (limit_deriv hc hc1.le z).deriv
  have h := integral_deriv hc hc1.le (slope_cont hc) (curvature_cont hc)
    (fun _ hx => curvature_bound hc hx) (fun z _ hx => slope_deriv z hx) b
  rw [e,h.deriv]
  refine ⟨rfl,intervalIntegral.integral_pos hc1 (curvature_cont hc b)
    (fun x _ => by unfold curvature; positivity) ⟨1,⟨hc1.le, le_rfl⟩,?_⟩⟩
  unfold curvature
  positivity

/-- The two linear lower bounds give coercivity for 1 < log ρ < 2.
The second comes from μ(v)² ≥ v, integrated against dx/x. -/
theorem entropy_bounds {ρ : ℝ} (hρ : 1 < ρ) (b : ℝ) :
    b * (log ρ - 1) ≤ Transfer.entropy ρ b ∧
    b * (log ρ / 2 - 1) ≤ Transfer.entropy ρ b := by
  have hr : 0 < ρ := by linarith
  have hc := inv_pos.mpr hr
  have hc1 := (inv_lt_one_of_one_lt₀ hρ).le
  have low : 0 ≤ limit ρ⁻¹ b := intervalIntegral.integral_nonneg hc1
    (fun _ _ => log_nonneg (mu_ge (exp_pos _).le))
  have cmp : ∀ x ∈ Set.Icc ρ⁻¹ 1, (-b/2)*(1/x) ≤ density b x := by
    intro x _
    have h := mu_eq (exp_pos (-b/x)).le
    have m := mu_ge (exp_pos (-b/x)).le
    have e : exp (-b/x) ≤ mu (exp (-b/x))^2 := by linarith
    have hlog := log_le_log (exp_pos _) e
    rw [log_exp, log_pow] at hlog
    push_cast at hlog
    unfold density
    rw [show (-b / 2) * (1 / x) = (-b / x) / 2 by ring]
    linarith only [hlog]
  have cont : ContinuousOn (fun x => (-b/2)*(1/x)) (Set.Icc ρ⁻¹ 1) := by
    intro x hx
    have hx' : 0 < x := hc.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have bound := intervalIntegral.integral_mono_on (μ := volume) hc1
    (cont.intervalIntegrable_of_Icc hc1) ((density_cont hc b).intervalIntegrable_of_Icc hc1) cmp
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hc zero_lt_one,
    one_div,inv_inv] at bound
  change (-b / 2) * log ρ ≤ limit ρ⁻¹ b at bound
  unfold Transfer.entropy
  constructor <;> linarith only [bound,low]

theorem entropy_deriv {ρ : ℝ} (hρ : 1 < ρ) (b : ℝ) :
    HasDerivAt (Transfer.entropy ρ) (deriv (limit ρ⁻¹) b + (log ρ - 1)) b := by
  have hr : 0 < ρ := by linarith
  have h := limit_deriv (inv_pos.mpr hr) (inv_lt_one_of_one_lt₀ hρ).le b
  rw [h.deriv]
  unfold Transfer.entropy
  simpa only [one_mul] using h.fun_add ((hasDerivAt_id' b).mul_const (log ρ - 1))

private theorem attained {ρ : ℝ} (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ) :
    ∃ b : ℝ, ∀ z : ℝ, Transfer.entropy ρ b ≤ Transfer.entropy ρ z := by
  let E := Transfer.entropy ρ
  let L := E 0 / (log ρ / 2 - 1)
  let U := E 0 / (log ρ - 1)
  have hl : log ρ / 2 - 1 < 0 := by linarith
  have hr := sub_pos.mpr h₁
  have nonneg : 0 ≤ E 0 := by simpa [E] using (entropy_bounds hρ 0).1
  have hs : 0 ∈ Set.Icc L U :=
    ⟨div_nonpos_of_nonneg_of_nonpos nonneg hl.le,div_nonneg nonneg hr.le⟩
  have cont : Continuous E := continuous_iff_continuousAt.mpr fun z =>
    (entropy_deriv hρ z).continuousAt
  obtain ⟨b,_,minb⟩ := isCompact_Icc.exists_isMinOn ⟨0,hs⟩ cont.continuousOn
  refine ⟨b,fun z => ?_⟩
  by_cases hz : E z ≤ E 0
  · obtain ⟨pos,neg⟩ := entropy_bounds hρ z
    exact isMinOn_iff.mp minb z ⟨(div_le_iff_of_neg hl).mpr (neg.trans hz),
      (le_div_iff₀ hr).mpr (pos.trans hz)⟩
  exact (isMinOn_iff.mp minb 0 hs).trans (le_of_not_ge hz)

private theorem stationary {ρ b : ℝ} (hρ : 1 < ρ)
    (h : ∀ z : ℝ, Transfer.entropy ρ b ≤ Transfer.entropy ρ z) :
    -deriv (limit ρ⁻¹) b = log ρ - 1 := by
  have localmin : IsLocalMin (Transfer.entropy ρ) b :=
    (show IsMinOn (Transfer.entropy ρ) Set.univ b from
      isMinOn_iff.mpr fun z _ => h z).isLocalMin univ_mem
  linarith only [localmin.hasDerivAt_eq_zero (entropy_deriv hρ b)]

theorem limit_slope_strict {ρ : ℝ} (hρ : 1 < ρ) :
    StrictMono (deriv (limit ρ⁻¹)) := by
  have hr : 0 < ρ := by linarith
  exact strictMono_of_deriv_pos fun z =>
    (limit_second (inv_pos.mpr hr) (inv_lt_one_of_one_lt₀ hρ) z).2

/-- The unique limiting tilt characterized in Proposition 4.2. -/
theorem limiting_tilt {ρ : ℝ} (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ) :
    ∃! b : ℝ, -deriv (limit ρ⁻¹) b = log ρ - 1 := by
  obtain ⟨b,hb⟩ := attained h₁ h₂ hρ
  have h := stationary hρ hb
  exact ⟨b,h,fun z hz => (limit_slope_strict hρ).injective (neg_injective (hz.trans h.symm))⟩

/-- Any solution of the limiting mean equation uniquely minimizes the
tilted entropy, so it supplies the strict comparison in the finite argument. -/
theorem strict_at_tilt {ρ b : ℝ} (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ)
    (hb : -deriv (limit ρ⁻¹) b = log ρ - 1) :
    ∀ z : ℝ, z ≠ b → Transfer.entropy ρ b < Transfer.entropy ρ z := by
  obtain ⟨u,hu⟩ := attained h₁ h₂ hρ
  have e : u = b := (limiting_tilt h₁ h₂ hρ).unique (stationary hρ hu) hb
  subst u
  intro z ne
  by_contra! hz
  exact ne ((limiting_tilt h₁ h₂ hρ).unique (stationary hρ (fun x => hz.trans (hu x))) hb)

/-- The minimizer exists under the numerical hypotheses of Theorems 1.2–1.3. -/
theorem entropy_minimizer {ρ : ℝ} (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ) :
    ∃ b : ℝ, ∀ z : ℝ, z ≠ b → Transfer.entropy ρ b < Transfer.entropy ρ z := by
  obtain ⟨b,hb,_⟩ := limiting_tilt h₁ h₂ hρ
  exact ⟨b,strict_at_tilt h₁ h₂ hρ hb⟩

/-- Every candidate value of the entropy is strictly positive in the
interior regime. At zero tilt the Perron eigenvalue is greater than one. -/
theorem entropy_pos {ρ : ℝ} (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ) (b : ℝ) :
    0 < Transfer.entropy ρ b := by
  rcases lt_trichotomy b 0 with neg | zero | pos
  · exact (mul_pos_of_neg_of_neg neg (by linarith : log ρ / 2 - 1 < 0)).trans_le
      (entropy_bounds hρ b).2
  · subst b
    rw [Transfer.entropy, zero_mul, add_zero, limit]
    have hp : 0 < ρ := by linarith
    have hm : 1 < mu 1 := by
      have m := mu_ge (show (0:ℝ) ≤ 1 by norm_num)
      refine m.lt_of_ne ?_
      intro e
      have h := mu_eq (show (0:ℝ) ≤ 1 by norm_num)
      rw [← e] at h
      norm_num at h
    refine intervalIntegral.integral_pos (inv_lt_one_of_one_lt₀ hρ)
      (density_cont (inv_pos.mpr hp) 0)
      (fun x _ => log_nonneg (mu_ge (exp_pos _).le))
      ⟨1,⟨(inv_lt_one_of_one_lt₀ hρ).le,le_rfl⟩,?_⟩
    simpa [density] using log_pos hm
  · exact (mul_pos pos (sub_pos.mpr h₁)).trans_le (entropy_bounds hρ b).1

/-- Section 5, Step 2 for the exact weights. The finite equation admits
a unique solution for all large M, converging to the unique limiting tilt. -/
theorem reservoir_solution {ρ : ℝ} (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ)
    (F B : ℕ → Finset ℕ) (H : ℕ → ℚ)
    (sparse : Tendsto (fun M : ℕ => ((F M).card : ℝ) / M) atTop (𝓝 0))
    (sub : ∀ᶠ M in atTop, B M ⊆ F M)
    (shrinks : Tendsto (fun M => (H M : ℝ)) atTop (𝓝 0)) :
    ∃ (b : ℝ) (t : ℕ → ℝ),
      -deriv (limit ρ⁻¹) b = log ρ - 1 ∧
      0 < Transfer.entropy ρ b ∧
      Tendsto t atTop (𝓝 b) ∧
      Tendsto (fun M => mean (Ioc (Rounded.lower ρ M) M \ F M) M (t M))
        atTop (𝓝 (log ρ - 1)) ∧
      ∀ᶠ M in atTop, ∀ z : ℝ,
        mean (Ioc (Rounded.lower ρ M) M \ F M) M z = target ρ B H M ↔ z = t M := by
  obtain ⟨b,hb,_⟩ := limiting_tilt h₁ h₂ hρ
  have strict := strict_at_tilt h₁ h₂ hρ hb
  obtain ⟨t,ht,eq⟩ := reservoir_tilt hρ F B H sparse sub shrinks strict
  have hd := target_tendsto hρ F B H sparse sub shrinks
  refine ⟨b,t,hb,entropy_pos h₁ h₂ hρ b,ht,hd.congr' (eq.mono fun _ e => e.symm),?_⟩
  have hp : 0 < ρ := by linarith
  have uniq := eventual_unique (P := limit ρ⁻¹) (b := b)
    (fun z => pressure_limit (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hρ)
      z (Rounded.lower ρ) (Transfer.lower_ratio hρ) F sparse) hd strict
  filter_upwards [uniq,eq] with M h e
  exact fun z => ⟨fun hz => h.unique hz e,fun hz => hz.symm ▸ e⟩

/-- Convex differentiable approximants with pointwise convergence to a
C¹ function have locally uniformly convergent first derivatives. The proof
bounds every derivative on a small interval between two fixed secants. -/
private theorem secant_convergence {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (df : Differentiable ℝ f) (cont : Continuous (deriv f))
    (point : ∀ z, Tendsto (fun M => g M z) atTop (𝓝 (f z)))
    (convex : ∀ᶠ M in atTop, Differentiable ℝ (g M) ∧ Monotone (deriv (g M))) :
    TendstoLocallyUniformly (fun M => deriv (g M)) (deriv f) atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he x
  obtain ⟨δ,hd,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := x)) (ε/2)
    (half_pos he)
  let l := x - δ/2
  let p := x - δ/4
  let q := x + δ/4
  let r := x + δ/2
  have lp : l < p := by unfold l p; linarith
  have px : p < x := by unfold p; linarith
  have xq : x < q := by unfold q; linarith
  have qr : q < r := by unfold q r; linarith
  have close (y : ℝ) (hy : l < y) (hy' : y < r) :
      -ε/2 < deriv f y - deriv f x ∧ deriv f y - deriv f x < ε/2 := by
    have dist : dist y x < δ := by
      rw [Real.dist_eq,abs_lt]
      unfold l at hy
      unfold r at hy'
      constructor <;> linarith
    have e := near dist
    rw [Real.dist_eq,abs_lt] at e
    exact ⟨by linarith [e.1],e.2⟩
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope f (deriv f) lp df.continuous.continuousOn
    (fun z _ => (df z).hasDerivAt)
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope f (deriv f) qr df.continuous.continuousOn
    (fun z _ => (df z).hasDerivAt)
  have hl : deriv f x - ε/2 < (f p - f l) / (p-l) := by
    rw [← eu]
    linarith only [(close u hu.1 (hu.2.trans (px.trans (xq.trans qr)))).1]
  have hr : (f r - f q) / (r-q) < deriv f x + ε/2 := by
    rw [← ev]
    linarith only [(close v ((lp.trans (px.trans xq)).trans hv.1) hv.2).2]
  refine ⟨Set.Ioo p q,Ioo_mem_nhds px xq,?_⟩
  filter_upwards [convex,(((point p).sub (point l)).div_const (p-l)).eventually_const_lt hl,
    (((point r).sub (point q)).div_const (r-q)).eventually_lt_const hr] with M hg low high
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope (g M) (deriv (g M)) lp
    hg.1.continuous.continuousOn (fun z _ => (hg.1 z).hasDerivAt)
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope (g M) (deriv (g M)) qr
    hg.1.continuous.continuousOn (fun z _ => (hg.1 z).hasDerivAt)
  intro y hy
  have low' := (low.trans_eq ez.symm).trans_le (hg.2 (hz.2.trans hy.1).le)
  have high' := (hg.2 (hy.2.trans hw.1).le).trans_lt (ew.trans_lt high)
  have a := close y (lp.trans hy.1) (hy.2.trans qr)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [low',high',a.1,a.2]

/-- Qualitative local uniform convergence for the first derivatives in
Proposition 4.2. The linear error bound in that proposition is stronger. -/
theorem pressure_deriv_limit {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (L : ℕ → ℕ) (hL : Tendsto (fun M => (L M : ℝ) / M) atTop (𝓝 c))
    (F : ℕ → Finset ℕ) (hF : Tendsto (fun M => ((F M).card : ℝ) / M) atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun M => deriv (pressure (Ioc (L M) M \ F M) M))
      (deriv (limit c)) atTop := by
  apply secant_convergence (fun z => (limit_deriv hc hc1.le z).differentiableAt)
    _ (fun z => pressure_limit hc hc1 z L hL F hF)
  · filter_upwards [eventually_gt_atTop 0] with M hm
    let S := Ioc (L M) M \ F M
    refine ⟨fun z => (pressure_deriv S M z hm).differentiableAt,?_⟩
    intro x y hxy
    rw [(pressure_deriv S M x hm).deriv, (pressure_deriv S M y hm).deriv]
    by_cases h : ∃ n ∈ S, 0 < n
    · exact neg_le_neg ((mean_strictAnti S M hm h).antitone hxy)
    · rw [mean_zero_if_no_site h, mean_zero_if_no_site h]
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (differentiableAt_of_deriv_ne_zero (limit_second hc hc1 z).2.ne').continuousAt

/-- In the positive-rate regime a separate nonemptiness hypothesis is
unnecessary. The weighted growth statement alone implies Theorem 1.2. -/
theorem weighted_implies_unweighted {ρ b : ℝ}
    (h₁ : 1 < log ρ) (h₂ : log ρ < 2) (hρ : 1 < ρ) (B : ℕ → Finset ℕ)
    (rate : Tendsto (fun M => log (Rounded.weighted (Rounded.lower ρ M) M
      (Rounded.paperX M) (Rounded.paperY M) (B M)).card / M)
      atTop (𝓝 (Transfer.entropy ρ b))) :
    Tendsto (fun M => log (Rounded.unweighted (Rounded.lower ρ M) M
      (Rounded.paperX M) (Rounded.paperY M)).card / M) atTop (𝓝 (Transfer.entropy ρ b)) := by
  refine Transfer.unweighted_of_weighted hρ B ?_ rate
  filter_upwards [rate.eventually_const_lt (entropy_pos h₁ h₂ hρ b)] with M h
  by_contra! empty
  simp [empty] at h

end Paper287.TiltLimit

end
