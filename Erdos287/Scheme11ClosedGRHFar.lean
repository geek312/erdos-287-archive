import Erdos287.Scheme11GroupedSieve
import Erdos287GapTheory.CoefficientBounds
import Erdos287GapTheory.WeightedBV

/-! Explicit costs of expanding the discrete sieve. The estimates
count divisor tuples; they do not assume any prime discrepancy bound. -/
namespace Erdos287.Scheme11ClosedGRHFar
open Finset Erdos287GapTheory.AffineSieve OAI.LargePrimeGaps
open scoped Classical
noncomputable section

theorem divisorSum_bound (K X : ℕ) :
    (∑ m ∈ Icc 1 X, (divisorMultiplicity K m : ℝ)) ≤ (X:ℝ) * (1 + Real.log X)^K := by
  calc
    _ ≤ ∑ m ∈ Icc 1 X, (X:ℝ) * ((divisorMultiplicity K m : ℝ)/m) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨lo,hi⟩ := mem_Icc.mp hm
      have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from lo)
      rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
    _ ≤ (X:ℝ) * (harmonic X:ℝ)^K := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_divisorMultiplicity_reciprocal_le K X)
        (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by rw [harmonic_eq_sum_Icc]; positivity) (harmonic_le_one_add_log X) _) (Nat.cast_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Scheme11Grouped Scheme10Far Chen.LinearSieve

private theorem harmonic_pos (X : ℕ) : 0 ≤ (harmonic X:ℝ) := by
  rw [harmonic_eq_sum_Icc]
  positivity

theorem support_card_bound (X P : ℕ) :
    ((support (ι:=ι) X P).card:ℝ) ≤ (X:ℝ) * (1 + Real.log X)^(Fintype.card ι) :=
  support_count.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (harmonic_pos X) (harmonic_le_one_add_log X) _) (Nat.cast_nonneg _))

theorem sieveMass_bound (X P : ℕ) : sieveMass P X ≤ (1+Real.log X)^2 := by
  unfold sieveMass
  rw [Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (n.totient:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (harmonic X:ℝ)^2 := by simpa only [one_div] using sum_totient_reciprocal_le X
    _ ≤ _ := pow_le_pow_left₀ (harmonic_pos X) (harmonic_le_one_add_log X) _

variable {X P : ℕ} {B : ℝ} {y : (ι → ℕ) → ℝ}

/-- Explicit L1 estimate for the transformed Maynard coefficients. -/
theorem coefficient_variation (hB : 0 ≤ B) (hy : ∀ r ∈ support X P, |y r| ≤ B) :
    (∑ d ∈ support X P, |coefficients X P y d|) ≤
      X * B * (1 + Real.log X)^(5 * Fintype.card ι) := by
  have hn := harmonic_pos X
  have hp := hn.trans (harmonic_le_one_add_log X)
  have hm : 0 ≤ sieveMass P X := sum_nonneg fun _ _ => by positivity
  apply (coefficient_total hB hy).trans
  calc
    _ ≤ (X * (1 + Real.log X)^Fintype.card ι) *
        (B * ((1+Real.log X)^2)^Fintype.card ι * ((1+Real.log X)^2)^Fintype.card ι) := by
      gcongr
      · exact harmonic_le_one_add_log X
      · exact sieveMass_bound X P
    _ = _ := by rw [← pow_mul]; ring

/-- Total variation at one endpoint of the actual double-marked Rosser
transform, before deleting any incompatible CRT branches. -/
theorem rosser_variation (hB : 0 ≤ B) (hy : ∀ r ∈ support X P, |y r| ≤ B)
    (i j : ι) (R : RosserCut) :
    (∑ d ∈ marked X P i j, ∑ e ∈ marked X P i j, ∑ t ∈ Icc 1 ⌊R.D⌋₊,
      |coefficients X P y d * coefficients X P y e * coeff R t|) ≤
      (X * B * (1 + Real.log X)^(5 * Fintype.card ι))^2 * ⌊R.D⌋₊ := by
  let l := coefficients X P y
  let S := marked X P i j
  have hs : (∑ d ∈ S, |l d|) ≤ X * B * (1 + Real.log X)^(5 * Fintype.card ι) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      abs_nonneg _)).trans (coefficient_variation hB hy)
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ∑ _t ∈ Icc 1 ⌊R.D⌋₊, |l d| * |l e| := by
      refine sum_le_sum fun d _ => sum_le_sum fun e _ => sum_le_sum fun t _ => ?_
      rw [abs_mul,abs_mul]
      exact mul_le_of_le_one_right (by positivity) (abs_rosserCoefficient_le_one R.P R.z true R.D t)
    _ = (∑ d ∈ S, |l d|)^2 * ⌊R.D⌋₊ := by
      rw [pow_two,Finset.sum_mul,Finset.sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun e _ => by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hs _) (Nat.cast_nonneg _)

end
end Erdos287.Scheme11ClosedGRHFar
