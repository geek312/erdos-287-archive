import Erdos287.Scheme15RoughEffective
import Erdos287.Scheme15Divisor

/-! Asymptotic form of the conditional rough variance bound. -/
namespace Erdos287.Scheme15Rough
open Filter Real
noncomputable section

private theorem cost {X : ℕ} {ε y : ℝ} {A : ℕ}
    (xp : 1 ≤ X) (ep : 0 < ε) (yp : 0 ≤ y) (yu : y ≤ (X:ℝ)^(ε / (A+1))) :
    y^A ≤ (X:ℝ)^ε := by
  refine (pow_le_pow_left₀ yp yu A).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast xp) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem log_cost {ε : ℝ} (ep : 0 < ε) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, (1 + log X)^A ≤ (X:ℝ)^ε := by
  have dp : 0 < ε / (A + 1) := by positivity
  have lim := (tendsto_rpow_atTop dp).comp tendsto_natCast_atTop_atTop
  have bound := (isLittleO_log_rpow_atTop dp).def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop 1,lim.eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually bound] with X x h b
  have l := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast x)
  change ‖log X‖ ≤ 1/2 * ‖(X:ℝ)^(ε/(A+1))‖ at b
  change 2 ≤ (X:ℝ)^(ε/(A+1)) at h
  rw [Real.norm_of_nonneg l,Real.norm_of_nonneg (by positivity)] at b
  exact cost x ep (by positivity) (by linarith)

theorem divisor_cost {ε : ℝ} (ep : 0 < ε) (C : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, h ≤ X → (h.divisors.card:ℝ)^C ≤ (X:ℝ)^ε := by
  have dp : 0 < ε / (C + 1) := by positivity
  filter_upwards [eventually_ge_atTop 1,Scheme15Pool.divisor_bound dp] with X x div h hu
  exact cost x ep (by positivity) (div h hu)

theorem variance_of_grh_perron {onset : ℕ → ℝ → ℕ}
    (g : Scheme7.DirichletGRH) (p : RoughPerron onset) : RoughShortTwistVariance := by
  intro F _ δ dp du A C
  have ep : 0 < δ/64 := by positivity
  have lim := (tendsto_rpow_atTop ep).comp tendsto_natCast_atTop_atTop
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (onset F (δ/64)),
    lim.eventually_ge_atTop 10, log_cost ep A, divisor_cost ep C] with X x start large lg dv
  exact effective g p dp du x start large lg dv

end
end Erdos287.Scheme15Rough
