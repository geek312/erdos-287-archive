import Erdos287PrimeTheory.Scheme17ModelPrefix

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000

open ErdosSeriesLimit

def modelScale (N d : ℕ) := 2*twinPrimeConstant*parityFactor d/Real.log N

theorem model_factor (N d k : ℕ) :
    rhoPlus twinPrimeConstant N (d*k) =
      modelScale N d * (modelG d k + (μ d:ℝ) * twistedG d k) := by
  by_cases co : k.Coprime d
  · simp only [rhoPlus, modelScale, twistedG,modelG,coe_mk,if_pos co,
      parityFactor_mul co.symm,isMultiplicative_moebius.2 co.symm,Int.cast_mul]
    ring
  have bad : ¬ Squarefree (d*k) := fun h => co (Nat.coprime_of_squarefree_mul h).symm
  simp [rhoPlus,parityFactor,bad,twistedG,modelG,co]

theorem model_count_eq {d : ℕ} (pd : 0 < d) (N u : ℕ) :
    (∑ m ∈ Ioc 0 u with d ∣ m, rhoPlus twinPrimeConstant N m) =
      modelScale N d * ((∑ i ∈ Icc 1 (u/d), modelG d i) +
          (μ d:ℝ) * ∑ i ∈ Icc 1 (u/d), twistedG d i) := by
  have eq : ((Ioc 0 u).filter (d ∣ ·)) = (Icc 1 (u/d)).image (d * ·) := by
    ext m;rw [mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨h,k⟩,⟨i,rfl⟩⟩
      refine ⟨i, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h,?_⟩,rfl⟩
      rwa [Nat.le_div_iff_mul_le pd,mul_comm]
    · rintro ⟨j,h,rfl⟩
      obtain ⟨l,k⟩ := mem_Icc.mp h
      exact ⟨⟨Nat.mul_pos pd l, by rwa [mul_comm,← Nat.le_div_iff_mul_le pd]⟩,dvd_mul_right _ _⟩
  rw [eq,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pd h)]
  simp_rw [model_factor]
  rw [←mul_sum,sum_add_distrib,←mul_sum]

def zeroError (N d u : ℕ) := movingError twinPrimeConstant N d 0 u

theorem zero_error_eq {N d u : ℕ} (pd : 0 < d) (odd : Odd d) (sf : Squarefree d)
    {R : ℝ} (b : modelMoment d R) :
    zeroError N d u = modelScale N d *
      (((∑ i ∈ Icc 1 (u/d), modelG d i) - (u:ℝ)/d * ∑' n, modelEuler d n)
          + (μ d:ℝ) * ∑ i ∈ Icc 1 (u/d), twistedG d i) := by
  have he := modelEuler_normalization odd sf (modelEuler_sum b)
  have ph : 0 < d.totient := Nat.totient_pos.mpr pd
  have ce : modelScale N d * ((u:ℝ)/d * ∑' n, modelEuler d n) =
      (u:ℝ)/(d.totient * Real.log N) := by
    unfold modelScale
    rw [←div_div]
    rw [div_mul_eq_mul_div]
    congr 1
    field_simp
    linear_combination (u:ℝ)*he
  rw [zeroError,movingError,model_count_eq pd,Nat.cast_zero,sub_zero,←ce]
  ring

theorem moving_error_sub {d l u : ℕ} (N : ℕ) (hl : l ≤ u) :
    movingError twinPrimeConstant N d l u = zeroError N d u - zeroError N d l := by
  have e := sum_Ioc_consecutive
    (fun m => if d ∣ m then rhoPlus twinPrimeConstant N m else 0) (Nat.zero_le l) hl
  simp only [zeroError,movingError,sum_filter,←e,Nat.cast_zero]
  ring

end
end Erdos287PrimeTheory.Fusion

