import Erdos287PrimeTheory.EbadiLocalFourier
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open MeasureTheory AddCircle
open private poly continuous_poly poly_coeff int_cont from Erdos287PrimeTheory.ShiftedPairVariance
local notation "μ₀" => (@haarAddCircle 1 inferInstance)

def kernel (T : Finset ℕ) (y : Circle₁) := ∑ m ∈ T, fourier (-(m:ℤ)) y

def kernelMass (T : Finset ℕ) := ∫ y, ‖kernel T y‖ ∂μ₀

theorem completion {T U : Finset ℕ} (sub : T ⊆ U) (w : ℕ → ℝ) (x : Circle₁) :
    weighted T w x = ∫ y, kernel T y * weighted U w (x+y) ∂μ₀ := by
  let k := fun m : ℕ => (m:ℤ)
  let a := fun m : ℕ => (w m:ℂ)*fourier (k m) x
  have tr : ∀ y, weighted U w (x+y) = poly U k a y := by
    intro y
    unfold weighted poly
    apply sum_congr rfl
    intro m _
    simp only [a,k,fourier_apply,smul_add,toCircle_add,Circle.coe_mul,mul_assoc]
  simp only [tr,kernel,sum_mul]
  rw [integral_finsetSum T (f:=fun i y => fourier (-(i:ℤ)) y * poly U k a y) (fun i _ => int_cont
    ((fourier (-(i:ℤ))).continuous.mul (continuous_poly U k a)))]
  apply sum_congr rfl
  intro m hm
  change a m = fourierCoeff (poly U k a) m
  rw [poly_coeff,sum_eq_single_of_mem m (sub hm)]
  · simp [k]
  · intro n _ ne
    exact if_neg (by unfold k;omega)

theorem completion_bound {T U : Finset ℕ} (sub : T ⊆ U) (w : ℕ → ℝ)
    (x : Circle₁) {B : ℝ} (u : ∀ z, ‖weighted U w z‖ ≤ B) :
    ‖weighted T w x‖ ≤ kernelMass T * B := by
  rw [completion sub w x,kernelMass,←integral_mul_const]
  have ct : Continuous (kernel T) := by unfold kernel;fun_prop
  have cw : Continuous (weighted U w) := continuous_poly ..
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (int_cont (ct.mul (cw.comp (continuous_const.add continuous_id)))).norm
       ((int_cont ct).norm.mul_const _) ?_)
  intro y
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left (u (x+y)) (norm_nonneg _)

end
end Erdos287PrimeTheory.EbadiLocal

