import Divisors287.Consequences

namespace Erdos287.ClassicalDI.DivisorBounds
open Finset Denominator Dispersion
noncomputable section
set_option maxHeartbeats 1400000
attribute [local irreducible] sieveDimension M0 groupCount blockSize

theorem uniform (pair : PairMomentBudget) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (sieveDimension ^ 10) ∧
      ∃ c : ℝ, 0 < c ∧ supply M0 D sieveDimension c := by
  obtain ⟨G⟩ := Template145.exists_actual_template
  have dim := Template145.actual_dimension
  have hd : G.template.modulus ≤ 2 ^ (sieveDimension ^ 10) := by
    rw [← dim]
    exact G.modulus_le_dyadic (by rw [dim]; exact sieveDimension_ge_million)
  refine ⟨G.template.modulus,G.template.modulus_pos,hd,rate G dim,rate_pos G dim,?_⟩
  intro M hM
  have h := Threshold.modulus_le_sqrt
    (show (M0:ℝ) ≤ M by exact_mod_cast hM)
    (show (0:ℝ) < G.template.modulus by exact_mod_cast G.template.modulus_pos)
    (by exact_mod_cast hd)
  have hs : (G.template.modulus:ℝ)^2 ≤ (M:ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  exact ⟨by exact_mod_cast hs,many_pairs G dim pair hM⟩

end
end Erdos287.ClassicalDI.DivisorBounds
