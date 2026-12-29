import Erdos287PrimeTheory.EbadiLocalDivisor
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open MeasureTheory AddCircle
open private continuous_poly int_cont parseval memLp_cont from Erdos287PrimeTheory.ShiftedPairVariance
local notation "μ₀" => (@haarAddCircle 1 inferInstance)

def major (B : Set Circle₁) (Q S : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) :=
  (fourierCoeff (B.indicator (fun x => weighted S w x * primePart Q x)) h).re

theorem remainder_bessel {B : Set Circle₁} (mb : MeasurableSet B) (T Q S : Finset ℕ)
    (w : ℕ → ℝ) {K : ℝ} (u : ∀ x ∉ B, ‖weighted S w x‖ ≤ K) :
    ∑ h ∈ T, (corr Q S w h - major B Q S w h)^2 ≤ K^2 * (Q.card:ℝ) := by
  let f := fun x => weighted S w x * primePart Q x
  have c : Continuous f := (continuous_poly ..).mul (continuous_poly ..)
  have cc : ∀ h : ℕ, corr Q S w h - major B Q S w h =
      (fourierCoeff (Bᶜ.indicator f) h).re := by
    intro h
    have point : B.indicator f + Bᶜ.indicator f = f := by
      ext x
      by_cases hx : x ∈ B <;> simp [hx]
    have e := congrFun (fourierCoeff.add ((int_cont c).indicator mb)
      ((int_cont c).indicator mb.compl)) h
    rw [point] at e
    change fourierCoeff f h = fourierCoeff (B.indicator f) h + fourierCoeff (Bᶜ.indicator f) h at e
    rw [show fourierCoeff f h = _ from corr_coeff Q S w h] at e
    rw [sub_eq_iff_eq_add,add_comm]
    exact congrArg Complex.re e
  have hf := (memLp_cont c).indicator mb.compl
  have v := parseval hf
  have inj : Function.Injective (fun m:ℕ => (m:ℤ)) := Nat.cast_injective
  have b := (v.summable.comp_injective inj).sum_le_tsum T (fun _ _ => sq_nonneg _)
  have z := b.trans ((tsum_comp_le_tsum_of_inj v.summable (fun _ => sq_nonneg _) inj).trans v.tsum_eq.le)
  refine (sum_le_sum ?_).trans (z.trans ?_)
  · intro h _
    rw [cc,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · have lo : MemLp (primePart Q) 2 μ₀ := memLp_cont (continuous_poly ..)
    rw [←prime_energy,←integral_const_mul]
    apply integral_mono (hf.integrable_norm_pow' (p:=2)) ((lo.integrable_norm_pow' (p:=2)).const_mul _)
    intro x
    by_cases hx : x ∈ B
    · simp [hx]; positivity
    · simp only [f,Set.indicator_of_mem (Set.mem_compl hx),norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (u x hx) 2) (sq_nonneg _)

def majorTotal (N H : ℕ) (R : ℝ) (v : ℕ → ℝ) (h : ℕ) :=
  ∑ j ∈ blocks N H, major (arcs H R) (Q N H j) (S N H j) v h

theorem local_remainder {D H N : ℕ} {R : ℝ} (dp : 1 ≤ D) (rp : 1 ≤ R)
    (dR : (D:ℝ) ≤ H/R) (hN : H ≤ N) (n₂ : 2 ≤ N)
    (w : ℕ → ℝ) (hw : ∀ d ∈ Icc 1 D, |w d| ≤ 1) (T : Finset ℕ) :
    ∑ h ∈ T, (total N H (divisorWeight D w) h-majorTotal N H R (divisorWeight D w) h)^2 ≤
      (blocks N H).card * ∑ j ∈ blocks N H, (288*((H:ℝ)/R)*log N)^2 * (Q N H j).card := by
  simp only [total,majorTotal,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => sq_sum_le_card_mul_sum_sq).trans ?_
  rw [←mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    remainder_bessel (measurable_arcs H R) _ _ _ _ (local_minor dp rp dR hN n₂ w hw j))
    (by positivity)

end
end Erdos287PrimeTheory.EbadiLocal

