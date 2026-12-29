import Erdos287.Scheme14Fourier
import Erdos287.Scheme14Mode
import Erdos287.Scheme14ModeSum

/-! A quantitative one-sided Fourier criterion for a pool of rational reciprocals.
The only input about the high modes is separation at integer frequencies. -/
namespace Erdos287.Scheme14Completion
open Finset Real Scheme14Fourier
noncomputable section
set_option maxHeartbeats 1600000

variable {M ρ c : ℝ} {U : Finset ℕ} {D : ℕ} [NeZero D] {ξ : ℚ}

/-- The supremum and the cubic budget only need checking at the boundary. -/
theorem positive_probability {B R : ℝ}
    (hp : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hU : ∀ n ∈ U, 0 < n) (hd : ∀ n ∈ U, n ∣ D)
    (hs : ∑ n ∈ U, (1:ℚ)/n < 1) (lo : 0 ≤ ξ) (hi : ξ < 1)
    (grid : ∃ k : ℤ, (D:ℚ)*ξ = k)
    (mean : (ξ:ℝ) = ρ * ∑ n ∈ U, (1:ℝ)/n)
    (arg : ∀ n ∈ U, 2*π*(B/n) ≤ 1)
    (taylor : ρ * ∑ n ∈ U, (2*π*(B/n))^3 ≤ 1)
    (sep : ∀ h : ℤ, -(D:ℤ) < 2*h → 2*h ≤ D → B < |(h:ℝ)| →
      R ≤ ∑ n ∈ U, |(h:ℝ)/n - round ((h:ℝ)/n)|^2)
    (tail : log D < 8*ρ*(1-ρ)*R) :
    0 < prob U ρ ξ := by
  have bound (t : ZMod D) :
      0 ≤ (coeff U ρ ξ t).re ∨ ‖coeff U ρ ξ t‖ ≤ exp (-(8*ρ*(1-ρ)*R)) := by
    rcases le_or_gt |(hrep t : ℝ)| B with low|high
    · have b := low_budget hp low arg taylor
      exact Or.inl (Scheme14Mode.low hp hu mean b.1 b.2)
    have r := sep (hrep t) (hrep_bounds t).1 (hrep_bounds t).2 high
    right
    refine (Scheme14Mode.high hp hu (hrep t) ξ U).trans (exp_le_exp.mpr ?_)
    have j := mul_le_mul_of_nonneg_left r (show 0 ≤ 8*ρ*(1-ρ) by
      have := sub_nonneg.mpr hu
      positivity)
    linarith only [j]
  have q := positive_sum _ (coeff_zero U ρ ξ) tail bound
  rw [← inversion ρ hU hd hs lo hi grid] at q
  have p : 0 < (D:ℝ) * prob U ρ ξ := by
    simpa using q
  exact pos_of_mul_pos_right p (by positivity)

/-- Exact completion from high-mode separation and an explicit Taylor budget. -/
theorem exact_completion_of_fourier_separation
    (mp : 0 < M) (large : 4*π ≤ M^((1:ℝ)/3))
    (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (rare : ρ * (4*π)^3 ≤ 1)
    (size : (U.card:ℝ) ≤ M) (hl : ∀ n ∈ U, M/2 ≤ n)
    (hd : ∀ n ∈ U, n ∣ D) (hs : ∑ n ∈ U, (1:ℚ)/n < 1)
    (lo : 0 ≤ ξ) (hi : ξ < 1) (grid : ∃ k : ℤ, (D:ℚ)*ξ = k)
    (mean : (ξ:ℝ) = ρ * ∑ n ∈ U, (1:ℝ)/n)
    (_cp : 0 < c)
    (sep : ∀ h : ℤ, -(D:ℤ) < 2*h → 2*h ≤ D → M^((2:ℝ)/3) < |(h:ℝ)| →
      c*M^((11:ℝ)/60) ≤ ∑ n ∈ U, |(h:ℝ)/n - round ((h:ℝ)/n)|^2)
    (tail : log D < 8*ρ*(1-ρ)*(c*M^((11:ℝ)/60))) :
    0 < prob U ρ ξ ∧ ∃ T ⊆ U, ∑ n ∈ T, (1:ℚ)/n = ξ := by
  have npos : ∀ n ∈ U, 0 < n := fun n hn =>
    Nat.cast_pos.mp ((half_pos mp).trans_le (hl _ hn))
  have b := sparse_budget mp hp rare size hl large
  have q := positive_probability hp hu npos hd hs lo hi grid mean b.1 b.2 sep tail
  exact ⟨q,subset_of_pos q⟩

end
end Erdos287.Scheme14Completion
