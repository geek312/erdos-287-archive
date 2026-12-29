import Erdos287PrimeTheory.EbadiLocalAverage
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open MeasureTheory

def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n

/-- A quantitative hypothesis, with square-mean Fourier peaks and arbitrary
logarithmic savings. No inference from a qualitative uniformity theorem. -/
def MRTShortMobiusUniformity (ψ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
  ∀ᶠ Y : ℝ in atTop, ∀ B : ℝ, Y^(ψ+ε) ≤ B → B ≤ Y →
    IntegrableOn (fun y => peak (segment y B) mu^2) (Set.Icc 0 Y) ∧
    (∫ y in Set.Icc 0 Y, peak (segment y B) mu^2) ≤ C*Y*B^2/(log Y)^(2*A)

theorem mobius_blocks {ψ : ℝ} (mrt : MRTShortMobiusUniformity ψ)
    {ε A : ℝ} (ep : 0 < ε) (ap : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ L R : ℝ, 0 < L → Y^(ψ+ε) ≤ 2*L → 2*L ≤ Y →
    ∀ (J : Finset ℕ) (a : ℕ → ℝ),
    (∀ j ∈ J, Set.Icc (a j-L) (a j) ⊆ Set.Icc 0 Y) →
    (∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → a i+L < a j) →
    (∀ j ∈ J, kernelMass (segment (a j) L) ≤ R) →
    ∑ j ∈ J, peak (segment (a j) L) mu ^ 2 ≤ 8*C*R^2*Y*L/(log Y)^(2*A) := by
  obtain ⟨C,cp,u⟩ := mrt ε ep A ap
  refine ⟨C,cp,?_⟩
  filter_upwards [u] with Y f L R lp a b J t dom sep kg
  obtain ⟨i,g⟩ := f (2*L) a b
  apply le_of_mul_le_mul_left _ lp
  exact (fixed_length J t mu lp dom sep kg i).trans
    ((mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by ring))

theorem chen_exponent : (1/2 : ℝ) + (1-1/2)*(4/7) = 11/14 := by norm_num
theorem single_exponent : (1/2 : ℝ) + (1-1/2)*(2/3) = 5/6 := by norm_num

end
end Erdos287PrimeTheory.EbadiLocal

