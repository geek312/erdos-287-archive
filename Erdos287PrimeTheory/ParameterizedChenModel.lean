import Mathlib

/-! The normalized continuum volume of three ordered prime factors.
With product x and logarithmic first and second factors u,v the density is
du dv/[uv(1-u-v)]. Integrating v from u to (1-u)/2 and substituting
w=(1-3u)/(1-u) gives the kernel below. -/
open Set Real
open scoped Interval

namespace Erdos287PrimeTheory.ParameterizedChen
noncomputable section

def tripleKernel (w : ℝ) := (Real.log (1+w)-Real.log (1-w))/(1-w)

def tripleVolume (b : ℝ) := ∫ w in (0:ℝ)..b, tripleKernel w

private def lowerP (w : ℝ) := 2*w+2*w^2+2*w^3+2*w^4
private def upperP (w : ℝ) := 2*w+2*w^2+(8/3)*w^3+(8/3)*w^4+8*w^5

private theorem kernel_bounds {w : ℝ} (h0 : 0≤w) (h1 : w≤1/4) :
    lowerP w ≤ tripleKernel w ∧ tripleKernel w ≤ upperP w := by
  have hlt : |w|<1 := by rw [abs_of_nonneg h0]; linarith
  have pos := Real.abs_log_sub_add_sum_range_le hlt 4
  have neg := Real.abs_log_sub_add_sum_range_le (x := -w) (by simpa using hlt) 4
  simp only [abs_neg,abs_of_nonneg h0,sub_neg_eq_add] at pos neg
  norm_num [Finset.sum_range_succ,abs_le] at pos neg
  have hs : 0<1-w := by linarith
  have tail : w^5/(1-w) ≤ (4/3)*w^5 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [mul_nonneg (show 0≤1/4-w by linarith) (pow_nonneg h0 5)]
  have L : 2*w+2/3*w^3-8/3*w^5 ≤ Real.log (1+w)-Real.log (1-w) := by
    rcases pos with ⟨p1,p2⟩; rcases neg with ⟨n1,n2⟩
    linarith
  have U : Real.log (1+w)-Real.log (1-w) ≤ 2*w+2/3*w^3+8/3*w^5 := by
    rcases pos with ⟨p1,p2⟩; rcases neg with ⟨n1,n2⟩
    linarith
  have sq : w^2 ≤ 1/16 := by nlinarith [mul_nonneg (show 0≤1/4-w by linarith) (show 0≤1/4+w by linarith)]
  constructor
  · apply (le_div_iff₀ hs).mpr
    dsimp [lowerP]
    apply le_trans _ L
    nlinarith only [mul_nonneg (sub_nonneg.mpr sq) (pow_nonneg h0 3),pow_nonneg h0 3,pow_nonneg h0 5]
  · apply (div_le_iff₀ hs).mpr
    dsimp [upperP]
    apply U.trans
    nlinarith only [mul_nonneg (show 0≤1/4-w by linarith) (pow_nonneg h0 5),pow_nonneg h0 5]

private theorem kernel_continuous : ContinuousOn tripleKernel (Icc 0 (1/4:ℝ)) := by
  unfold tripleKernel
  fun_prop (disch := intros; obtain ⟨_,_⟩ := ‹_ ∈ Set.Icc _ _›; linarith)

/-- Rational enclosure of the full mass at exponent 3/11 (w=1/4). -/
theorem tripleVolume_enclosure :
    75/1000 ≤ tripleVolume (1/4) ∧ tripleVolume (1/4) ≤ 153/2000 := by
  have h : (∫ w in (0:ℝ)..(1/4),lowerP w) ≤ tripleVolume (1/4) :=
    intervalIntegral.integral_mono_on (by norm_num) ((by unfold lowerP; fun_prop : Continuous lowerP).intervalIntegrable ..)
      ((Set.uIcc_of_le (by norm_num : (0:ℝ)≤1/4) ▸ kernel_continuous).intervalIntegrable)
      (fun w hw => (kernel_bounds hw.1 hw.2).1)
  have g : tripleVolume (1/4) ≤ ∫ w in (0:ℝ)..(1/4),upperP w :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((Set.uIcc_of_le (by norm_num : (0:ℝ)≤1/4) ▸ kernel_continuous).intervalIntegrable)
      ((by unfold upperP; fun_prop : Continuous upperP).intervalIntegrable ..) (fun w hw => (kernel_bounds hw.1 hw.2).2)
  unfold lowerP at h
  unfold upperP at g
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    integral_pow] at h g
  have first : (∫ x in (0:ℝ)..(1/4), 2*x) = 1/16 := by
    rw [intervalIntegral.integral_const_mul 2 (fun x : ℝ => x),integral_id]
    norm_num
  rw [first] at h g
  constructor <;> linarith

/-- In the equal-level linear-sieve comparison the logarithmic lower
profile fails to cover the triple mass at level 11/20, and covers it at 4/7. -/
theorem equal_level_model_sign :
    Real.log (((11/20:ℝ)/(3/11))-1) < tripleVolume (1/4) ∧
    tripleVolume (1/4) < Real.log (((4/7:ℝ)/(3/11))-1) := by
  obtain ⟨hlo,hhi⟩ := tripleVolume_enclosure
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<61/60)
  have l := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<23/21)
  norm_num at u l ⊢
  constructor <;> linarith

/-- Usual continuum main term for the unsieved products in the class 1 modulo 4.
The cutoff is relative to the outer endpoint 2N at every product x. -/
def triprimeMainTerm (N : ℕ) : ℝ :=
  (∫ x in (N:ℝ)..(2*(N:ℝ)),
    let a := (3/11:ℝ)*Real.log (2*(N:ℝ))/Real.log x
    tripleVolume (min (1/4) (max 0 ((1-3*a)/(1-a))))/Real.log x)/2

private theorem clipped_bounds (w : ℝ) :
    0 ≤ tripleVolume (min (1/4) (max 0 w)) ∧ tripleVolume (min (1/4) (max 0 w)) ≤ tripleVolume (1/4) := by
  let b := min (1/4:ℝ) (max 0 w)
  have hb0 : 0≤b := le_min (by norm_num) (le_max_left ..)
  have hb : b≤1/4 := min_le_left .. 
  have pos (v : ℝ) (hv : v∈Set.Icc 0 (1/4:ℝ)) : 0≤tripleKernel v := by
    apply le_trans _ (kernel_bounds hv.1 hv.2).1
    unfold lowerP
    positivity [hv.1]
  have hI : IntervalIntegrable tripleKernel MeasureTheory.volume 0 (1/4) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1/4)]
    exact kernel_continuous
  constructor
  · exact intervalIntegral.integral_nonneg hb0 (fun v hv => pos v ⟨hv.1,hv.2.trans hb⟩)
  · apply intervalIntegral.integral_mono_interval le_rfl hb0 hb ?_ hI
    apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
    exact MeasureTheory.ae_of_all _ (fun v hv => pos v ⟨hv.1.le,hv.2⟩)

theorem triprimeMainTerm_bounds_sharp {N : ℕ} (hn : 1<N) :
    0 ≤ triprimeMainTerm N ∧ triprimeMainTerm N ≤ (tripleVolume (1/4)/2)*(N:ℝ)/Real.log N := by
  have hN : (1:ℝ)<N := by exact_mod_cast hn
  have hn0 : (0:ℝ)≤N := by positivity
  have hle : (N:ℝ)≤2*N := by linarith
  have L := Real.log_pos hN
  unfold triprimeMainTerm
  constructor
  · apply div_nonneg _ (by norm_num)
    apply intervalIntegral.integral_nonneg hle
    intro x hx
    exact div_nonneg (clipped_bounds _).1 (Real.log_nonneg (hN.le.trans hx.1))
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(N:ℝ)) (b:=2*(N:ℝ))
      (f:=fun x => tripleVolume (min (1/4) (max 0 ((1-3*((3/11:ℝ)*Real.log (2*N)/Real.log x))/
        (1-(3/11:ℝ)*Real.log (2*N)/Real.log x))))/Real.log x)
      (C:=tripleVolume (1/4)/Real.log N) (by
        intro x hx
        rw [Set.uIoc_of_le hle] at hx
        have hxL := Real.log_le_log (by linarith : (0:ℝ)<N) hx.1.le
        rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (clipped_bounds _).1 (L.le.trans hxL))]
        exact ((div_le_div_of_nonneg_right (clipped_bounds _).2 (L.le.trans hxL))).trans
          (div_le_div_of_nonneg_left (by linarith [tripleVolume_enclosure.1]) L hxL))
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)] at H
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (le_abs_self _).trans (H.trans_eq (by ring))

theorem triprimeMainTerm_bounds {N : ℕ} (hn : 1<N) :
    0 ≤ triprimeMainTerm N ∧ triprimeMainTerm N ≤ (153/4000)*(N:ℝ)/Real.log N := by
  obtain ⟨pos,up⟩ := triprimeMainTerm_bounds_sharp hn
  refine ⟨pos,up.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hn.le))
  exact mul_le_mul_of_nonneg_right (by linarith [tripleVolume_enclosure.2]) (Nat.cast_nonneg N)


theorem ordered_inner_integral {u : ℝ} (ha : 3/11≤u) (hb : u≤1/3) :
    (∫ v in u..(1-u)/2, 1/(u*v*(1-u-v))) = log ((1-2*u)/u)/(u*(1-u)) := by
  have hr : u ≤ (1-u)/2 := by linarith
  have hu : 0 < u := by linarith
  have h1 : 0<1-u := by linarith
  have h2 : 0<1-2*u := by linarith
  let F := fun v : ℝ => (log v-log (1-u-v))/(u*(1-u))
  have der : ∀ v ∈ uIcc u ((1-u)/2), HasDerivAt F (1/(u*v*(1-u-v))) v := by
    rw [uIcc_of_le hr]
    intro v hv
    have vp : 0<v := hu.trans_le hv.1
    have den : 0<1-u-v := by linarith [hv.2]
    have inner := ((hasDerivAt_id v).const_sub (1-u)).log den.ne'
    have d := ((Real.hasDerivAt_log vp.ne').sub inner).div_const (u*(1-u))
    convert d using 1 <;> first | rfl | skip
    change 1/(u*v*(1-u-v)) = (v⁻¹ - -1/(1-u-v))/(u*(1-u))
    field_simp [hu.ne',vp.ne',den.ne',h1.ne']
    ring
  have int : IntervalIntegrable (fun v : ℝ => 1/(u*v*(1-u-v))) MeasureTheory.volume u ((1-u)/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    apply continuousOn_const.div (by fun_prop)
    intro v hv
    exact mul_ne_zero (mul_ne_zero hu.ne' (hu.trans_le hv.1).ne') (by linarith [hv.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der int,Real.log_div h2.ne' hu.ne']
  dsimp [F]
  rw [show 1-u-(1-u)/2 = (1-u)/2 by ring,show 1-u-u=1-2*u by ring]
  ring

/-- The rational enclosure is for the full ordered triple-prime triangle. -/
theorem ordered_triple_volume_eq {a : ℝ} (ha : 3/11≤a) (hb : a≤1/3) :
    (∫ u in a..(1/3:ℝ), ∫ v in u..(1-u)/2, 1/(u*v*(1-u-v))) =
      tripleVolume ((1-3*a)/(1-a)) := by
  let f := fun u : ℝ => (1-3*u)/(1-u)
  let f' := fun u : ℝ => -2/(1-u)^2
  have der : ∀ u ∈ uIcc a (1/3:ℝ), HasDerivAt f (f' u) u := by
    rw [uIcc_of_le hb]
    intro u hu
    have hden : 1-u≠0 := by linarith [hu.2]
    have num := ((hasDerivAt_id u).const_mul 3).const_sub 1
    have den := (hasDerivAt_id u).const_sub 1
    convert num.div den hden using 1 <;> first | rfl | skip
    change -2/(1-u)^2 = ((-(3*1))*(1-u)-(1-3*u)*(-1))/(1-u)^2
    ring
  have dv : ContinuousOn f' (uIcc a (1/3:ℝ)) := by
    rw [uIcc_of_le hb]
    dsimp [f']
    apply continuousOn_const.div (by fun_prop)
    intro u hu
    exact pow_ne_zero _ (by linarith [hu.2] : 1-u≠0)
  have incl : f '' uIcc a (1/3:ℝ) ⊆ Icc 0 (1/4:ℝ) := by
    rw [uIcc_of_le hb]
    rintro _ ⟨u,hu,rfl⟩
    have pos : 0<1-u := by linarith [hu.2]
    exact ⟨div_nonneg (by linarith [hu.2]) pos.le,(div_le_iff₀ pos).mpr (by linarith [hu.1])⟩
  have subst := intervalIntegral.integral_comp_mul_deriv' der dv (kernel_continuous.mono incl)
  have endpt : f (1/3)=0 := by norm_num [f]
  rw [endpt,intervalIntegral.integral_symm (a:=0) (b:=f a)] at subst
  change _ = -(tripleVolume (f a)) at subst
  rw [← neg_inj,←subst,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hb] at hu
  change -(∫ v in u..(1-u)/2, 1/(u*v*(1-u-v))) = tripleKernel (f u) * f' u
  rw [ordered_inner_integral (ha.trans hu.1) hu.2]
  have up : 0<u := by linarith [hu.1]
  have den : 0<1-u := by linarith [hu.2]
  have top : 0<1-2*u := by linarith [hu.2]
  change - (log ((1-2*u)/u)/(u*(1-u))) = tripleKernel (f u)*f' u
  dsimp [tripleKernel,f,f']
  rw [show 1+(1-3*u)/(1-u) = 2*(1-2*u)/(1-u) by field_simp; ring,
    show 1-(1-3*u)/(1-u) = 2*u/(1-u) by field_simp; ring]
  rw [Real.log_div (by positivity) den.ne',Real.log_div (by positivity) den.ne',
    Real.log_mul (by norm_num) top.ne',Real.log_mul (by norm_num) up.ne',Real.log_div top.ne' up.ne']
  field_simp
  ring

end
end Erdos287PrimeTheory.ParameterizedChen
