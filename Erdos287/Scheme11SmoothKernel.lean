import Erdos287.Scheme10KernelStability

/-! Smooth product cutoffs in normalized coordinates y=t/h. -/
namespace Erdos287.Scheme11SmoothKernel
open MeasureTheory Set Real Filter Topology Scheme10Tensor Scheme10Simplex
open Scheme10.KernelBox Scheme10KernelStability
noncomputable section

variable {K : ℕ} {W S h : ℝ}

def ramp (n : ℕ) (x : ℝ) := smoothTransition ((n+1)*x-1)
def factor (W : ℝ) (n : ℕ) (x : ℝ) :=
  ramp n x * ramp n (W-1-x) / (1+x*ramp n x)
def wall (S : ℝ) (n : ℕ) (x : ℝ) := ramp n (S-x)
def approx (W S : ℝ) (n : ℕ) (t : Fin K → ℝ) :=
  wall S n (∑ i, t i) * ∏ i, factor W n (t i)

private theorem ramp_zero {x : ℝ} (hx : x ≤ 0) (n : ℕ) : ramp n x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private theorem ramp_one {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n in atTop, ramp n x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/x))]
    with n hn
  exact smoothTransition.one_of_one_le (by nlinarith [(div_le_iff₀ hx).mp hn])

private theorem denom (n : ℕ) (x : ℝ) : 1 ≤ 1+x*ramp n x := by
  by_cases hx : x ≤ 0
  · simp [ramp_zero hx]
  exact le_add_of_nonneg_right (mul_nonneg (not_le.mp hx).le (smoothTransition.nonneg _))

private theorem factor_bounds (n : ℕ) (x : ℝ) :
    factor W n x ∈ Icc (0:ℝ) 1 := by
  have d := denom n x
  have hd : 0 < 1+x*ramp n x := by linarith
  exact ⟨div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) hd.le,
    (div_le_one hd).mpr ((mul_le_one₀ (smoothTransition.le_one _)
      (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans d)⟩

private theorem ramp_c1 (n : ℕ) : ContDiff ℝ 1 (ramp n) :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun x : ℝ => (n+1)*x-1))

private theorem factor_c1 (W : ℝ) (n : ℕ) : ContDiff ℝ 1 (factor W n) := by
  exact ((ramp_c1 n).mul ((ramp_c1 n).comp (by fun_prop :
    ContDiff ℝ 1 (fun x : ℝ => W-1-x)))).div
      (contDiff_const.add (contDiff_id.mul (ramp_c1 n))) (fun x => by
        change 1+x*ramp n x ≠ 0
        linarith [denom n x])

theorem approx_c1 (W S : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (approx (K := K) W S n) := by
  unfold approx wall
  have hf := factor_c1 W n
  have hr := ramp_c1 n
  fun_prop

theorem approx_bounds (n : ℕ) (t : Fin K → ℝ) :
    approx W S n t ∈ Icc (0:ℝ) 1 := by
  have hp := Finset.prod_nonneg (s := Finset.univ) (fun i _ =>
    (factor_bounds (W := W) n (t i)).1)
  exact ⟨mul_nonneg (smoothTransition.nonneg _) hp, mul_le_one₀ (smoothTransition.le_one _)
    hp (Finset.prod_le_one (fun i _ => (factor_bounds n _).1)
      (fun i _ => (factor_bounds n _).2))⟩

theorem approx_compact (W S : ℝ) (n : ℕ) :
    HasCompactSupport (approx (K := K) W S n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0 : Fin K → ℝ)) (b := fun _ => W-1)) ?_
  intro t ht
  have hn (i : Fin K) : factor W n (t i) ≠ 0 := by
    intro hz
    apply ht
    unfold approx
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  constructor
  · intro i
    change 0 ≤ t i
    by_contra! hi
    exact hn i (by simp [factor,ramp_zero hi.le])
  · intro i
    change t i ≤ W-1
    by_contra! hi
    exact hn i (by simp [factor,ramp_zero (show W-1-t i ≤ 0 by linarith)])

theorem approx_vanish (n : ℕ) (t : Fin K → ℝ) (ht : S ≤ ∑ i, t i) :
    approx W S n t = 0 := by
  simp [approx,wall,ramp_zero (sub_nonpos.mpr ht)]

theorem approx_symm (n : ℕ) (t : Fin K → ℝ) (e : Equiv.Perm (Fin K)) :
    approx W S n (t ∘ e) = approx W S n t := by
  unfold approx
  rw [show (∑ i, (t ∘ e) i) = ∑ i, t i from Equiv.sum_comp e t,
    show (∏ i, factor W n ((t ∘ e) i)) = ∏ i, factor W n (t i)
      from Equiv.prod_comp e (fun i => factor W n (t i))]

private theorem ae_factor (W : ℝ) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (W-1)), ∀ᶠ n in atTop, factor W n x = g x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
  filter_upwards [ramp_one hx.1, ramp_one (sub_pos.mpr hx.2)] with n h₁ h₂
  simp [factor,g,h₁,h₂]

private theorem mass_upper {w : ℝ → ℝ} (p : Weight W w)
    (b : ∀ y, w y ≤ 1) : mass W w ≤ mass W (fun _ => 1) :=
  setIntegral_mono_on p.cont.integrableOn_Icc (continuousOn_const.integrableOn_Icc)
    measurableSet_Icc fun x _ => b x

private theorem fold_limit {w f : ℕ → ℝ → ℝ} {v l : ℝ → ℝ} {B : ℝ}
    (hp : ∀ n, Weight W (w n)) (hb : ∀ n y, w n y ≤ 1)
    (hw : ∀ᵐ y ∂volume.restrict (Icc 0 (W-1)), ∀ᶠ n in atTop, w n y = v y)
    (ha : ∀ n, Antitone (f n)) (hf : ∀ n x, 0 ≤ f n x) (hu : ∀ n x, f n x ≤ B)
    (ht : ∀ x, x ≠ S → Tendsto (fun n => f n x) atTop (𝓝 (l x)))
    (k : ℕ) (x : ℝ) (hx : x ≠ S) :
    Tendsto (fun n => fold W (w n) k (f n) x) atTop (𝓝 (fold W v k l x)) := by
  induction k generalizing x with
  | zero => exact ht x hx
  | succ k ih =>
    simp only [fold]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => B * mass W (fun _ => 1) ^ k) ?_ (integrable_const _) ?_ ?_
    · intro n
      have h : Antitone (fun t => fold W (w n) k (f n) (x+t)) :=
        fun _ _ h => fold_anti (hp n) (ha n) k (by gcongr)
      exact (((h.antitoneOn _).integrableOn_isCompact isCompact_Icc).mul_continuousOn
        (hp n).cont isCompact_Icc).aestronglyMeasurable
    · intro n
      refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
      have hz := fold_nonneg (hp n) (hf n) k (x+y)
      rw [Real.norm_of_nonneg (mul_nonneg hz ((hp n).nn y hy))]
      refine (mul_le_of_le_one_right hz (hb n y)).trans
        ((fold_le (hp n) (ha n) (hu n) k (x+y)).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mass_nn (hp n)) (mass_upper (hp n) (hb n)) k)
        ((hf n x).trans (hu n x))
    · have hm : ∀ᵐ y ∂volume.restrict (Icc 0 (W-1)), y ≠ S-x := by
        rw [ae_iff]
        simp
      filter_upwards [hw, hm] with y hy hne
      exact (ih (x+y) (by intro hh; apply hne; linarith)).mul
        (tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm))

private theorem p_factor (W : ℝ) (n : ℕ) : Weight W (factor W n) :=
  ⟨(factor_c1 W n).continuous.continuousOn,fun y _ => (factor_bounds n y).1⟩

private theorem wall_anti (S : ℝ) (n : ℕ) : Antitone (wall S n) := by
  intro a b hab
  apply smoothTransition.monotone
  gcongr

private theorem wall_limit (S x : ℝ) (hx : x ≠ S) :
    Tendsto (fun n => wall S n x) atTop (𝓝 (cut S x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [ramp_one (sub_pos.mpr h)] with n hn
    simp [wall,cut,hn,h.le]
  · exact Eventually.of_forall fun n => by
      simp [wall,cut,ramp_zero (sub_nonpos.mpr h.le),h.not_ge]

def approxInner (W S : ℝ) (j n : ℕ) (x : ℝ) :=
  (fold W (factor W n) j (wall S n) x)^2

def approxMoment (W S h : ℝ) (K j n : ℕ) :=
  h^(K+j) * fold W (fun y => (factor W n y)^2) (K-j) (approxInner W S j n) 0

theorem approxMoment_tendsto (hS : 0 < S) (K j : ℕ) :
    Tendsto (approxMoment W S h K j) atTop (𝓝 (moment W g S h K j)) := by
  have hf (n : ℕ) (x : ℝ) : 0 ≤ wall S n x := smoothTransition.nonneg _
  have hu (n : ℕ) (x : ℝ) : wall S n x ≤ 1 := smoothTransition.le_one _
  have hb (n : ℕ) (x : ℝ) : factor W n x ≤ 1 := (factor_bounds n x).2
  have hi (n : ℕ) (x : ℝ) := fold_nonneg (p_factor W n) (hf n) j x
  unfold approxMoment moment
  apply Tendsto.const_mul
  refine fold_limit (S := S) (fun n => weight_sq (p_factor W n))
    (fun n y => pow_le_one₀ (factor_bounds n y).1 (hb n y)) ?_
    ?_ (fun _ _ => sq_nonneg _) (B := (1*mass W (fun _ => 1)^j)^2)
    ?_ ?_ _ _ hS.ne
  · filter_upwards [ae_factor W] with y hy
    filter_upwards [hy] with n hn
    rw [hn]
  · intro n a b hab
    exact pow_le_pow_left₀ (hi n b) (fold_anti (p_factor W n) (wall_anti S n) j hab) 2
  · intro n x
    apply pow_le_pow_left₀ (hi n x) _ 2
    exact (fold_le (p_factor W n) (wall_anti S n) (hu n) j x).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mass_nn (p_factor W n)) (mass_upper (p_factor W n) (hb n)) j)
        zero_le_one)
  · intro x hx
    exact (fold_limit (p_factor W) hb (ae_factor W) (wall_anti S) hf hu
      (wall_limit S) j x hx).pow 2

/-- Boundary values do not affect the moments. For the pointwise limit
on the coordinate box we take the open simplex. -/
def sharp (S : ℝ) (t : Fin K → ℝ) :=
  if (∑ i, t i) < S then ∏ i, g (t i) else 0

abbrev boxMeasure (W : ℝ) (K : ℕ) :=
  Measure.pi (fun _ : Fin K => volume.restrict (Icc 0 (W-1)))

private theorem ae_approx (W S : ℝ) :
    ∀ᵐ t ∂boxMeasure W K, ∀ᶠ n in atTop, approx W S n t = sharp S t := by
  have h (i : Fin K) : ∀ᵐ t ∂boxMeasure W K,
      ∀ᶠ n in atTop, factor W n (t i) = g (t i) :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin K => volume.restrict (Icc 0 (W-1))) i).ae (ae_factor W)
  filter_upwards [ae_all_iff.mpr h] with t ht
  by_cases hS : (∑ i, t i) < S
  · filter_upwards [eventually_all.mpr ht,ramp_one (sub_pos.mpr hS)] with n hn h₁
    simp [approx,wall,h₁,sharp,hS,hn]
  · exact Eventually.of_forall fun n => by simp [approx_vanish n t (le_of_not_gt hS),sharp,hS]

private theorem sharp_meas (S : ℝ) : Measurable (sharp (K := K) S) := by
  unfold sharp g
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_const
  · fun_prop
  · fun_prop

private theorem error_bound (n : ℕ) :
    ∀ᵐ t ∂boxMeasure W K, ‖approx W S n t - sharp S t‖ ≤ 1 := by
  filter_upwards [ae_approx W S] with t ht
  obtain ⟨m,hm⟩ := ht.exists
  rw [← hm,Real.norm_eq_abs,abs_le]
  have hn := approx_bounds (W := W) (S := S) n t
  have ho := approx_bounds (W := W) (S := S) m t
  constructor <;> linarith [hn.1,hn.2,ho.1,ho.2]

theorem box_L2 (W S : ℝ) (K : ℕ) :
    Tendsto (fun n => ∫ t, (approx W S n t - sharp S t)^2 ∂boxMeasure W K)
      atTop (𝓝 0) := by
  have h : (0:ℝ) = ∫ _t, (0:ℝ) ∂boxMeasure W K := by simp
  conv_rhs => rw [h]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (((approx_c1 W S n).continuous.measurable.sub
      (sharp_meas S)).pow_const 2).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [error_bound (W := W) (S := S) (K := K) n] with t ht
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ht
  · filter_upwards [ae_approx W S] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    simp [hn]

/-- Persistence of the strict first and second inequalities. The
threshold can be chosen after fixing any desired open range. -/
theorem strict_transfer (hS : 0 < S) {a b c : ℝ}
    (hI : 0 < moment W g S h K 0)
    (hJ : a < K * (moment W g S h K 1 / moment W g S h K 0))
    (hC : b * moment W g S h K 2 / moment W g S h K 0 <
       c * (moment W g S h K 1 / moment W g S h K 0)^2) :
    ∀ᶠ n in atTop, 0 < approxMoment W S h K 0 n ∧
      a < K * (approxMoment W S h K 1 n / approxMoment W S h K 0 n) ∧
      b * approxMoment W S h K 2 n / approxMoment W S h K 0 n <
        c * (approxMoment W S h K 1 n / approxMoment W S h K 0 n)^2 := by
  have t := approxMoment_tendsto (W := W) (h := h) hS K
  have q := (t 1).div (t 0) hI.ne'
  exact ((t 0).eventually_const_lt hI).and
    (((q.const_mul (K:ℝ)).eventually_const_lt hJ).and
      ((((t 2).const_mul b).div (t 0) hI.ne').eventually_lt ((q.pow 2).const_mul c) hC))

theorem eleven_margins {r : ℕ} (hr : 110000000000 ≤ r) :
    let k := 11*2^r
    let F := approxMoment (Scheme10Kernel.width k) (Scheme10Kernel.cap k)
      (Scheme10Kernel.step k) k
    ∀ᶠ n in atTop, Margins (2^r) (F 0 n) (F 1 n) (F 2 n) := by
  intro k F
  have hw : 1 < Scheme10Kernel.width k := by
    have hu : 0 < Scheme10Kernel.width k := by unfold Scheme10Kernel.width k; positivity
    exact (log_pos_iff hu.le).mp (lt_of_lt_of_le (by norm_num) (Scheme10Kernel.dyadic_width hr))
  have hs : 0 < Scheme10Kernel.cap k := by
    have hp : 0 < Scheme10Kernel.width k := by linarith
    have hp' : 0 < 1-1/Scheme10Kernel.width k := sub_pos.mpr ((div_lt_one hp).mpr hw)
    have hl : 1 ≤ log (Scheme10Kernel.width k)/(1-1/Scheme10Kernel.width k) := by
      rw [le_div_iff₀ hp',one_mul,one_div]
      exact one_sub_inv_le_log_of_pos hp
    have hd : 0 < Scheme10Kernel.drift (Scheme10Kernel.width k) :=
      div_pos (by linarith) hp
    unfold Scheme10Kernel.cap
    positivity
  exact margins_eventually hr (approxMoment_tendsto hs k 0)
    (approxMoment_tendsto hs k 1) (approxMoment_tendsto hs k 2)

/-- On a measure-preserving split into outer and marked variables, the L²
error after integration over the marked variables also tends to zero. -/
theorem marked_L2 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : 0 < ν.real univ) {e : X × Y ≃ᵐ (Fin K → ℝ)}
    (he : MeasurePreserving e (μ.prod ν) (boxMeasure W K)) (S : ℝ) :
    Tendsto (fun n => ∫ x, (∫ y, (approx W S n (e (x,y)) - sharp S (e (x,y))) ∂ν)^2 ∂μ)
      atTop (𝓝 0) := by
  let d := fun n z => approx W S n (e z) - sharp S (e z)
  have hd (n : ℕ) : Measurable (d n) :=
    ((approx_c1 W S n).continuous.measurable.sub (sharp_meas S)).comp e.measurable
  have hb (n : ℕ) : ∀ᵐ z ∂μ.prod ν, ‖d n z‖ ≤ 1 :=
    he.quasiMeasurePreserving.ae (error_bound n)
  refine inner_error_tendsto (d := d) hν ?_ ?_ ?_
  · exact fun n => (integrable_const (1:ℝ)).mono' (hd n).aestronglyMeasurable (hb n)
  · intro n
    refine (integrable_const (1:ℝ)).mono' ((hd n).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb n] with z hz
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  · refine (box_L2 W S K).congr' (Eventually.of_forall fun n => ?_)
    exact (he.integral_comp e.measurableEmbedding
      (fun t => (approx W S n t - sharp S t)^2)).symm

end
end Erdos287.Scheme11SmoothKernel

