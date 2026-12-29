import Erdos287PrimeTheory.EbadiLocalMobius
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open TauCeti AddCircle MeasureTheory

theorem kernel_bound {A B : ℕ} {L : ℝ} (lp : 0 < L)
    (cap : ((B-A:ℕ):ℝ) ≤ L) (x : ℝ) (hx : |x| ≤ 1/2) :
    ‖kernel (Ioc A B) (x:Circle₁)‖ ≤ 2*(|x|+L⁻¹)⁻¹ := by
  have phase : kernel (Ioc A B) (x:Circle₁) =
      ∑ m ∈ Ioc A B, expTwoPiI (m*(-x)) := by
    unfold kernel
    apply sum_congr rfl
    intro m _
    rw [fourier_coe_apply,TauCeti.expTwoPiI_def]
    push_cast
    congr 1;ring
  rw [phase]
  refine (norm_sum_Ioc_expTwoPiI_le_ite_min_inv_distInt cap (-x)).trans ?_
  have r : distInt (-x) = |x| := by
    rw [distInt_eq_norm, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr,
      abs_neg]
    simpa only [abs_neg,abs_one] using hx
  rw [r,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  split
  next e => rw [e,zero_add,mul_inv_cancel₀ lp.ne'];norm_num
  next e =>
    rw [mul_add]
    have x₀ := lt_of_le_of_ne (abs_nonneg x) (Ne.symm e)
    have a := mul_le_mul_of_nonneg_right (min_le_left L |x|⁻¹) (inv_nonneg.mpr lp.le)
    have b := mul_le_mul_of_nonneg_right (min_le_right L |x|⁻¹) x₀.le
    rw [mul_inv_cancel₀ lp.ne'] at a
    rw [inv_mul_cancel₀ e] at b
    linarith

private theorem kernel_integral {L : ℝ} (lp : 0 < L) :
    (∫ x : ℝ in -(1/2)..(1/2), 2*(|x|+L⁻¹)⁻¹) = 4*log (1+L/2) := by
  let g := fun x : ℝ => 2*(|x|+L⁻¹)⁻¹
  have c : Continuous g := by
    unfold g
    exact continuous_const.mul ((continuous_abs.add continuous_const).inv₀
      (fun x => (show 0 < |x|+L⁻¹ by positivity).ne'))
  have m : (∫ x in (0:ℝ)..(1/2), g x) = 2*log (1+L/2) := by
    calc
      _ = ∫ x in (0:ℝ)..(1/2), 2*(x+L⁻¹)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at hx
        simp only [g,abs_of_nonneg hx.1]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) L⁻¹,
          integral_inv,zero_add,div_inv_eq_mul]
        · congr 2
          ring_nf
          rw [mul_inv_cancel₀ lp.ne',add_comm]
        · rw [Set.uIcc_of_le (by linarith)]
          exact fun z => (not_le_of_gt (show 0 < 0+L⁻¹ by positivity)) z.1
  have n := intervalIntegral.integral_comp_neg (a:=0) (b:=1/2) g
  simp only [g,abs_neg,neg_zero] at n
  rw [←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ (0:ℝ)) (c.intervalIntegrable _ _),←n]
  change (∫ x in (0:ℝ)..(1/2), g x) + (∫ x in (0:ℝ)..(1/2), g x) = _
  rw [m];ring

theorem kernel_log {A B : ℕ} {L : ℝ} (lp : 0 < L) (cap : ((B-A:ℕ):ℝ) ≤ L) :
    kernelMass (Ioc A B) ≤ 4*log (1+L/2) := by
  rw [kernelMass,integral_haarAddCircle,inv_one,one_smul,
    ←AddCircle.intervalIntegral_preimage 1 (-(1/2)),show -(1/2:ℝ)+1=1/2 by norm_num,
    ←kernel_integral lp]
  have c : Continuous (kernel (Ioc A B)) := by unfold kernel;fun_prop
  have d : Continuous (fun x : ℝ => 2*(|x|+L⁻¹)⁻¹) :=
    continuous_const.mul ((continuous_abs.add continuous_const).inv₀
      (fun x => (show 0 < |x|+L⁻¹ by positivity).ne'))
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((c.norm.comp (by fun_prop : Continuous (fun x : ℝ => (x:Circle₁)))).intervalIntegrable ..)
    (d.intervalIntegrable ..)
  exact fun x hx => kernel_bound lp cap x (abs_le.mpr hx)

theorem segment_log {a L Y : ℝ} (an : 0 ≤ a) (lp : 0 < L) (y : 3 ≤ Y) (c : L ≤ Y) :
    kernelMass (segment a L) ≤ 4*log Y := by
  have cap : ((⌊a+L⌋₊-⌊a⌋₊:ℕ):ℝ) ≤ L+1 := by
    rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ a+L by linarith), Nat.lt_floor_add_one a]
  exact (kernel_log (by positivity) cap).trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by linarith)) (by norm_num))

/-- Completion over genuine subintervals with no assumption on the
Dirichlet kernel. The length in the averaged integral is exactly 2L. -/
theorem completion_average (J : Finset ℕ) (a : ℕ → ℝ) {L Y : ℝ} (w : ℕ → ℝ)
    (lp : 0 < L) (y : 3 ≤ Y) (c : L ≤ Y)
    (dom : ∀ j ∈ J, L ≤ a j ∧ a j ≤ Y)
    (sep : ∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → a i+L < a j)
    (hi : IntegrableOn (fun y => peak (segment y (2*L)) w^2) (Set.Icc 0 Y)) :
    L * ∑ j ∈ J, peak (segment (a j) L) w^2 ≤
      32*(log Y)^2 * ∫ y in Set.Icc 0 Y, peak (segment y (2*L)) w^2 := by
  rw [show 32*(log Y)^2=2*(4*log Y)^2 by ring]
  exact fixed_length J a w lp
    (fun j hj => Set.Icc_subset_Icc (sub_nonneg.mpr (dom j hj).1) (dom j hj).2) sep
    (fun j hj => segment_log (lp.le.trans (dom j hj).1) lp y c) hi

theorem mobius_average {ψ : ℝ} (mrt : MRTShortMobiusUniformity ψ)
    {ε A : ℝ} (ep : 0 < ε) (ap : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ L : ℝ, 0 < L → Y^(ψ+ε) ≤ 2*L → 2*L ≤ Y →
    ∀ (J : Finset ℕ) (a : ℕ → ℝ),
    (∀ j ∈ J, L ≤ a j ∧ a j ≤ Y) →
    (∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → a i+L < a j) →
    ∑ j ∈ J, peak (segment (a j) L) mu ^ 2 ≤ C*Y*L/(log Y)^(2*A) := by
  obtain ⟨C,cp,u⟩ := mobius_blocks mrt ep (show 0 < A+1 by linarith)
  refine ⟨128*C,by positivity,?_⟩
  filter_upwards [u,eventually_ge_atTop 3] with Y f y L lp r b J a dom sep
  have l : 0 < log Y := log_pos (by linarith)
  refine (f L (4*log Y) lp r b J a
    (fun j hj => Set.Icc_subset_Icc (sub_nonneg.mpr (dom j hj).1) (dom j hj).2) sep
    (fun j hj => segment_log (lp.le.trans (dom j hj).1) lp y (by linarith))).trans_eq ?_
  rw [show 2*(A+1)=2*A+2 by ring,rpow_add l,rpow_two]
  field_simp
  ring

end
end Erdos287PrimeTheory.EbadiLocal

