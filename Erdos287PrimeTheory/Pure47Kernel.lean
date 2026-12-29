import Erdos287PrimeTheory.Pure47Abel
import Erdos287PrimeTheory.ParameterizedChenModel

/-! Both Abel weights for the ordered region of three prime factors. -/
open Filter Finset Real Set MeasureTheory
open scoped Classical Topology Interval

namespace Erdos287PrimeTheory.Pure47
noncomputable section

def innerWeight (u v : ℝ) := (1-u-v)⁻¹
def outerWeight (u : ℝ) := (log (1-2*u)-log u)/(1-u)

theorem inner_integral {u : ℝ} (h1 : 3/11≤u) (h2 : u≤1/3) :
    (∫ v in u..(1-u)/2, innerWeight u v / v) = outerWeight u := by
  have h := ParameterizedChen.ordered_inner_integral h1 h2
  have hp : 0<u := by linarith
  have hs : 0<1-2*u := by linarith
  have H : (∫ v in u..(1-u)/2, innerWeight u v / v) =
      u*(∫ v in u..(1-u)/2, 1/(u*v*(1-u-v))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp [innerWeight]
    simp only [div_eq_mul_inv,mul_inv]
    field_simp [hp.ne']
  rw [H,h,outerWeight,log_div hs.ne' hp.ne']
  field_simp [hp.ne']

theorem outer_integral :
    (∫ u in (3/11:ℝ)..(1/3:ℝ), outerWeight u/u) = ParameterizedChen.tripleVolume (1/4) := by
  have H := ParameterizedChen.ordered_triple_volume_eq (a:=3/11) le_rfl (by norm_num)
  rw [show (1-3*(3/11:ℝ))/(1-3/11) = 1/4 by norm_num] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (3/11:ℝ)≤1/3)]
  intro u hu
  dsimp only
  rw [ParameterizedChen.ordered_inner_integral hu.1 hu.2,outerWeight,
    log_div (by linarith [hu.2]) (by linarith [hu.1])]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem inner_weight_bounds {u v : ℝ} (_h1 : 3/11≤u) (h2 : u≤1/3)
    (hv : v ∈ Set.Icc u ((1-u)/2)) : 0 ≤ innerWeight u v ∧ innerWeight u v ≤ 3 := by
  have h : 1/3 ≤ 1-u-v := by linarith [hv.2]
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_comm₀ (by linarith) (by norm_num : (0:ℝ)<3)).mpr
    (by norm_num; linarith)⟩

theorem inner_abel {X u ε : ℝ} (hX : 1<X) (h1 : 3/11≤u) (h2 : u≤1/3)
    (hε : 0≤ε) (hE : ∀ t, X^(3/11:ℝ) ≤ t → |Chen.primeReciprocalError t| ≤ ε) :
    (∑ q ∈ primesBetween X u ((1-u)/2), innerWeight u (exponent X q)*(q:ℝ)⁻¹) ≤
      outerWeight u + 6*ε := by
  let d := fun v : ℝ => 1/(1-u-v)^2
  have hp (v : ℝ) (hv : v∈Set.Icc u ((1-u)/2)) : 0<1-u-v := by linarith [hv.2]
  have hd (v : ℝ) (hv : v∈Set.Icc u ((1-u)/2)) : HasDerivAt (innerWeight u) (d v) v := by
    convert (((hasDerivAt_id v).const_sub (1-u)).inv (hp v hv).ne') using 1 <;> first | rfl | skip
    dsimp [d]
    ring
  have hc : ContinuousOn d (Set.Icc u ((1-u)/2)) :=
    continuousOn_const.div (by fun_prop) (fun v hv => pow_ne_zero _ (hp v hv).ne')
  have H := abel_log_weight hX (by linarith : 0<u) (by linarith : u≤(1-u)/2) hε
    _ _ hd hc (Or.inl fun t _ => by dsimp [d]; positivity) (fun _ hv => inner_weight_bounds h1 h2 hv)
    (fun t ht => hE t ((rpow_le_rpow_of_exponent_le hX.le h1).trans ht.1))
  rw [inner_integral h1 h2] at H
  linarith

private def outerDeriv (u : ℝ) :=
  ((-2/(1-2*u)-u⁻¹)*(1-u)+(log (1-2*u)-log u))/(1-u)^2

private theorem outer_analytic {u : ℝ} (h1 : 3/11≤u) (h2 : u≤1/3) :
    HasDerivAt outerWeight (outerDeriv u) u ∧ outerDeriv u ≤ 0 ∧
      0 ≤ outerWeight u ∧ outerWeight u ≤ 2 := by
  have h : 0<u := by linarith
  have k : 0<1-2*u := by linarith
  have k' : 0<1-u := by linarith
  have lpos : 0≤log (1-2*u)-log u := sub_nonneg.mpr (log_le_log h (by linarith))
  have lbound : log (1-2*u)-log u ≤ 1 := by
    rw [← log_div k.ne' h.ne']
    have q : (1-2*u)/u ≤ 2 := (div_le_iff₀ h).mpr (by linarith)
    linarith [log_le_sub_one_of_pos (div_pos k h)]
  refine ⟨?_,?_,div_nonneg lpos k'.le,(div_le_iff₀ k').mpr (by linarith)⟩
  · have H := ((((hasDerivAt_id u).const_mul 2).const_sub 1).log k.ne' |>.sub
      (hasDerivAt_log h.ne')).div ((hasDerivAt_id u).const_sub 1) k'.ne'
    convert H using 1 <;> first | rfl | skip
    dsimp [outerDeriv]
    ring
  · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hu : 2 ≤ u⁻¹ := (le_inv_comm₀ (by norm_num) h).mpr (by norm_num; linarith)
    have hw : 0≤2/(1-2*u) := by positivity
    have Z := mul_le_mul_of_nonneg_right (show -2/(1-2*u)-u⁻¹ ≤ -2 by rw [neg_div]; linarith) k'.le
    linarith

theorem outer_abel {X ε : ℝ} (hX : 1<X) (hε : 0≤ε)
    (hE : ∀ t, X^(3/11:ℝ) ≤ t → |Chen.primeReciprocalError t| ≤ ε) :
    (∑ p ∈ primesBetween X (3/11) (1/3), outerWeight (exponent X p)*(p:ℝ)⁻¹) ≤
      ParameterizedChen.tripleVolume (1/4) + 4*ε := by
  have hc : ContinuousOn outerDeriv (Set.Icc (3/11:ℝ) (1/3)) := by
    unfold outerDeriv
    have h₁ (x : ℝ) (hx : x∈Set.Icc (3/11:ℝ) (1/3)) : x≠0 := by linarith [hx.1]
    have h₂ (x : ℝ) (hx : x∈Set.Icc (3/11:ℝ) (1/3)) : 1-2*x≠0 := by linarith [hx.2]
    have h₃ (x : ℝ) (hx : x∈Set.Icc (3/11:ℝ) (1/3)) : (1-x)^2≠0 :=
      pow_ne_zero _ (by linarith [hx.2])
    fun_prop (disch := first | exact h₁ | exact h₂ | exact h₃)
  have H := abel_log_weight hX (by norm_num : (0:ℝ)<3/11) (by norm_num : (3/11:ℝ)≤1/3) hε
    _ _ (fun t ht => (outer_analytic ht.1 ht.2).1) hc
    (Or.inr fun t ht => (outer_analytic ht.1 ht.2).2.1)
    (fun t ht => (outer_analytic ht.1 ht.2).2.2) (fun t ht => hE t ht.1)
  rw [outer_integral] at H
  linarith

end
end Erdos287PrimeTheory.Pure47
