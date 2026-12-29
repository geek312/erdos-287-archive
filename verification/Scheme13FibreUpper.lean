import verification.Scheme13CubeBridge

/-! The weighted Cauchy inequality on one fibre used in the
Polymath8b upper bound for the Maynard variational problem. -/
namespace Erdos287.Scheme13FibreUpper
open Real MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000
variable {L K δ t : ℝ} {v : ℝ → ℝ}

def ratio (K : ℝ) := log K/(K-1)
def cost (K L t : ℝ) := L+(K-1)*t

theorem positive (hk : 1 < K) (hl : 0 < L) (ht : 0 ≤ t) : 0 < cost K L t :=
  add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_pos.mpr hk).le ht)

theorem integral_cost (hk : 1 < K) (hl : 0 < L) :
    (∫ t in Set.Icc 0 L, (1:ℝ)/cost K L t) = ratio K := by
  have u := sub_pos.mpr hk
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl.le]
  unfold cost ratio
  rw [intervalIntegral.integral_comp_add_mul (fun x : ℝ => 1/x) u.ne' L,
    mul_zero,add_zero,show L+(K-1)*L = K*L by ring,
    integral_one_div_of_pos hl (by positivity),mul_div_cancel_right₀ K hl.ne',smul_eq_mul]
  ring

theorem parabolic (hk : 1 < K) (hl : 0 < L) (hv : Continuous v) :
    (∫ t in Set.Icc 0 L, v t)^2 ≤
      ratio K * ∫ t in Set.Icc 0 L, cost K L t * (v t)^2 := by
  let S := ∫ t in Set.Icc 0 L, v t
  let R := ratio K
  have hr : 0 < R := div_pos (log_pos hk) (sub_pos.mpr hk)
  have cont : Continuous (cost K L) := by unfold cost; fun_prop
  have left : IntegrableOn (fun t => 2*S*v t) (Set.Icc 0 L) := (continuous_const.mul hv).integrableOn_Icc
  have right : IntegrableOn (fun t => R*(cost K L t * (v t)^2)) (Set.Icc 0 L) :=
    (continuous_const.mul (cont.mul (hv.pow 2))).integrableOn_Icc
  have extra : IntegrableOn (fun t => (S^2/R)*(1/cost K L t)) (Set.Icc 0 L) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_const.div cont.continuousOn
      (fun t ht => (positive hk hl ht.1).ne'))
  have c := setIntegral_mono_on left (right.add extra) measurableSet_Icc
    (fun t ht => show 2*S*v t ≤ R*(cost K L t * (v t)^2) + S^2/R*(1/cost K L t) by
      have w := positive hk hl ht.1
      field_simp
      nlinarith only [sq_nonneg (R*cost K L t*v t-S)])
  simp only [Pi.add_apply] at c
  rw [integral_add right extra,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_cost hk hl] at c
  change 2*S*S ≤ R*_ + S^2/R*R at c
  rw [div_mul_cancel₀ _ hr.ne'] at c
  change S^2 ≤ R*_
  linarith

theorem fibre (hk : 1 < K) (hl : L ≤ δ) (hv : Continuous v) (zero : ∀ t, L ≤ t → v t = 0) :
    (∫ t in Set.Icc 0 δ, v t)^2 ≤
      ratio K * ∫ t in Set.Icc 0 δ, cost K L t * (v t)^2 := by
  have h : Set.Icc 0 L ⊆ Set.Icc 0 δ := Set.Icc_subset_Icc le_rfl hl
  have z (x : ℝ) (hx : x ∈ Set.Icc 0 δ \ Set.Icc 0 L) : v x = 0 :=
    zero x (le_of_not_gt (fun u => hx.2 ⟨hx.1.1,u.le⟩))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc h z,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc h
      (show ∀ x ∈ Set.Icc 0 δ \ Set.Icc 0 L, cost K L x * (v x)^2 = 0 from
        fun x hx => by rw [z x hx]; ring)]
  rcases lt_or_ge 0 L with hp|hn
  · exact parabolic hk hp hv
  · have e (x : ℝ) (hx : x ∈ Set.Icc 0 L) := zero x (hn.trans hx.1)
    rw [setIntegral_eq_zero_of_forall_eq_zero e,setIntegral_eq_zero_of_forall_eq_zero
      (show ∀ x ∈ Set.Icc 0 L, cost K L x * (v x)^2 = 0 from fun x hx => by rw [e x hx]; ring)]
    norm_num

end
end Erdos287.Scheme13FibreUpper
