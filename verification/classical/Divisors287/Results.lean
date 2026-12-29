import Divisors287.Growth
import Divisors287.Supply
import Erdos287.ClassicalDI.NonSpectral.Assembly
import Erdos287.ClassicalDI.Main

/-! Unconditional conclusions for reciprocal sums, using the external
classical dispersion theorem at its own fixed dimension. -/
namespace Erdos287.ClassicalDI.DivisorBounds
open Denominator Filter
noncomputable section
attribute [local irreducible] sieveDimension M0 groupCount blockSize
set_option maxHeartbeats 1800000

theorem pair_budget : Dispersion.PairMomentBudget :=
  Dispersion.pairMomentBudget_of_distribution Moments145.PairMain.pairMainTermBudget
    (NonSpectral.pairRootDistribution_of_largeGammaBudget SharedShort.HB.largeGammaBudget_M0)

theorem disjoint_pairs :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (sieveDimension ^ 10) ∧
      ∃ c : ℝ, 0 < c ∧ supply M0 D sieveDimension c :=
  uniform pair_budget

theorem defect_alternative :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (sieveDimension ^ 10) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ M : ℕ, M0 ≤ M → ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ M) →
      0 < (missed M S).card + 2*(large D M S).card ∧
      c * M ≤ ((missed M S).card + 2*((large D M S).card:ℝ)) *
        Denominator.loss M ^ Denominator.order sieveDimension := by
  obtain ⟨D,hD,u,c,hc,H⟩ := disjoint_pairs
  exact ⟨D,hD,u,c,hc,fun M hm _ hs => alternatives H hm (Threshold.M0_pos.trans_le hm) hs⟩

theorem denominator_primes :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (sieveDimension ^ 10) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ M : ℕ, M0 ≤ M → ∀ S : Finset ℕ, dense S M →
      (large D M S).Nonempty ∧
      c * M ≤ 2 * ((large D M S).card:ℝ) * Denominator.loss M ^ Denominator.order sieveDimension ∧
      c * M * Real.log M ≤ 4 * Real.log (mass S).den *
        Denominator.loss M ^ Denominator.order sieveDimension := by
  obtain ⟨D,hD,u,c,hc,H⟩ := disjoint_pairs
  exact ⟨D,hD,u,c,hc,fun M hm _ hs => force H hm (Threshold.M0_ge_100000.trans hm) hs⟩

theorem near_linear :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (sieveDimension ^ 10) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, dense S M →
        (M:ℝ)^(1-ε) ≤ (large D M S).card ∧ (M:ℝ)^(1-ε) ≤ Real.log (mass S).den := by
  obtain ⟨D,hD,u,c,hc,H⟩ := disjoint_pairs
  exact ⟨D,hD,u,fun _ he => growth sieveDimension_pos hc H he⟩

theorem rational_finite (r : ℚ) :
    {S : Finset ℕ | mass S = r ∧ ∃ M, dense S M}.Finite := by
  obtain ⟨_,_,_,_,_,H⟩ := disjoint_pairs
  exact finite_rational H Threshold.M0_ge_100000 r

theorem rational_bound {S : Finset ℕ} {M : ℕ} (h : dense S M) :
    M < max M0 (2 ^ (sieveDimension ^ 10) * (mass S).den) := by
  obtain ⟨D,_,hd,_,_,H⟩ := disjoint_pairs
  by_cases hm : M0 ≤ M
  · exact (fixed_value H hm (Threshold.M0_ge_100000.trans hm) h).trans_le
      ((Nat.mul_le_mul_right _ hd).trans (le_max_right _ _))
  · exact (lt_of_not_ge hm).trans_le (le_max_left _ _)

theorem tail_nonintegral {S : Finset ℕ} {M : ℕ} (hm : M0 ≤ M) (h : dense S M) :
    1 < (mass S).den := by
  obtain ⟨_,_,_,_,_,H⟩ := disjoint_pairs
  exact nonintegral H hm (Threshold.M0_ge_100000.trans hm) h

end
end Erdos287.ClassicalDI.DivisorBounds
