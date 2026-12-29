import Erdos287PrimeTheory.ShiftedMajorApproximation
import Erdos287PrimeTheory.ShiftedSingularIntegral

/-! Exact scaling of the continuous major-arc model, uniform in the shift. -/

open Erdos287MajorArcs Filter Real MeasureTheory AddCircle
open scoped FourierTransform Topology Interval
namespace Erdos287PrimeTheory.ShiftedPairVariance
noncomputable section

private theorem set_eq_interval (f : ℝ → ℂ) {u v : ℝ} (huv : u ≤ v) :
    (∫ x in Set.Icc u v, f x) = ∫ x in u..v, f x := by
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le huv]

private theorem scale_pos (f : ℝ → ℂ) {u v c : ℝ} (huv : u ≤ v) (hc : 0 ≤ c) :
    (∫ x in Set.Icc (c*u) (c*v), f x) = (c:ℂ)*(∫ x in Set.Icc u v, f (c*x)) := by
  rw [set_eq_interval _ (mul_le_mul_of_nonneg_left huv hc),set_eq_interval _ huv]
  exact (intervalIntegral.smul_integral_comp_mul_left f c).symm

private theorem scale_neg (f : ℝ → ℂ) {u v c : ℝ} (huv : u ≤ v) (hc : c ≤ 0) :
    (∫ x in Set.Icc (c*v) (c*u), f x) = -(c:ℂ)*(∫ x in Set.Icc u v, f (c*x)) := by
  rw [set_eq_interval _ (mul_le_mul_of_nonpos_left huv hc),set_eq_interval _ huv,
    intervalIntegral.integral_symm,neg_mul,neg_inj]
  exact (intervalIntegral.smul_integral_comp_mul_left f c).symm

theorem scaled_dyadic_kernel (N : ℕ) (β : ℝ) :
    highModel N β * lowModel N β = ((N:ℂ)^2/2) * Archimedean.kernel (-(N:ℝ)*β) := by
  rw [Archimedean.kernel,Archimedean.fourier_interval,Archimedean.fourier_interval]
  have high := scale_pos (fun x => wave x β) (c:=(N:ℝ)) (by norm_num : (1:ℝ) ≤ 2) (Nat.cast_nonneg N)
  rw [mul_one,mul_comm (N:ℝ) 2] at high
  have low := scale_neg (fun x => wave (-2*x) β) (c:=-(N:ℝ)/2) (by norm_num : (-2:ℝ)≤ -1)
    (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  rw [show (-(N:ℝ)/2)*(-1) = (N:ℝ)/2 by ring,
      show (-(N:ℝ)/2)*(-2) = (N:ℝ) by ring] at low
  have h1 (x : ℝ) : wave ((N:ℝ)*x) β = Archimedean.phase (-(x*(-(N:ℝ)*β))) := by
    unfold wave Archimedean.phase
    congr 2
    ring
  have h2 (x : ℝ) : wave (-2*(-(N:ℝ)/2*x)) β = Archimedean.phase (-(x*(-(N:ℝ)*β))) := by
    rw [show -2*(-(N:ℝ)/2*x)=(N:ℝ)*x by ring,h1]
  simp only [h1] at high
  simp only [h2] at low
  rw [highModel,lowModel,high,low]
  push_cast
  ring

theorem integrated_dyadic_kernel {N : ℕ} (hn : 0 < N) {R : ℝ} (hR : 0 ≤ R) (h : ℤ) :
    (∫ β in Set.Icc (-(R/(N:ℝ))) (R/N),
        wave (-(h:ℝ)) β * (highModel N β * lowModel N β)) =
      (N:ℂ)*Archimedean.truncated R ((h:ℝ)/N) := by
  let f (β : ℝ) := wave (-(h:ℝ)) β * (highModel N β * lowModel N β)
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have sc := scale_neg f (c:=-(N:ℝ)⁻¹) (by linarith : -R≤R) (neg_nonpos.mpr (inv_nonneg.mpr np.le))
  rw [show -(N:ℝ)⁻¹*R = -(R/(N:ℝ)) by ring, show -(N:ℝ)⁻¹*(-R) = R/(N:ℝ) by ring] at sc
  have form (t : ℝ) : f (-(N:ℝ)⁻¹*t) =
      ((N:ℂ)^2/2)*(Archimedean.phase (t*((h:ℝ)/N))*Archimedean.kernel t) := by
    dsimp only [f]
    rw [scaled_dyadic_kernel, show -(N:ℝ)*(-(N:ℝ)⁻¹*t)=t by field_simp]
    have eq : wave (-(h:ℝ)) (-(N:ℝ)⁻¹*t) = Archimedean.phase (t*((h:ℝ)/N)) := by
      unfold wave Archimedean.phase
      congr 2
      ring
    rw [eq]; ring
  simp only [form,integral_const_mul,Complex.ofReal_neg,Complex.ofReal_inv,
      neg_neg] at sc
  change (∫ β in Set.Icc _ _, f β) = _
  rw [sc,Archimedean.truncated]
  push_cast
  generalize (∫ t in Set.Icc (-R) R, Archimedean.phase (t*((h:ℝ)/N))*Archimedean.kernel t) = z
  field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne'] <;> ring

end
end Erdos287PrimeTheory.ShiftedPairVariance
