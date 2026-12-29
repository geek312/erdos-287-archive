import ChenTheorem.Lemma9.LinearSieve.DensityRatio

namespace Chen.LinearSieve

theorem primeDensity_sieveProduct_dimension_one :
    ∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) ≤
          (1 + K / Real.log w) * (Real.log z / Real.log w) := by
  obtain ⟨K, hK, h⟩ := sieveIntervalProduct_dimension_one
  refine ⟨K, hK, fun w z hw hwz P hP hodd => ?_⟩
  rw [primeDensity_sieveProduct_ratio P hP hodd w z hwz]
  exact h w z hw hwz P hP hodd

end Chen.LinearSieve
