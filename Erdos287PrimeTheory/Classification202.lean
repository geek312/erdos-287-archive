import Erdos287PrimeTheory.ProthExtension
import Erdos287PrimeTheory.ConditionalGlobal

namespace Erdos287PrimeTheory
open Erdos287Certificate

theorem finite_classification_202 (N : ℕ) (pos : 1 ≤ N) (hi : N ≤ 10^202) :
    Window N ↔ N ∉ exceptions := by
  by_cases h : N ≤ 10^200
  · exact finite_classification N pos h
  have good : Window N := finite_coverage_202 N (by omega) hi
  have outside : N ∉ exceptions := by
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact iff_of_true good outside

/-- The verified part of the divisor-tail hypothesis holds with any cutoff y. -/
theorem certified_divisor_tail (N : ℕ) (lo : 10^200 < N) (hi : N ≤ 10^202) (y : ℝ) :
    -divisorSlice N (fun d => (d : ℝ) ≤ y) < divisorSlice N (fun d => y < (d : ℝ)) :=
  (tail_inequality_iff N y).mpr (extension_coverage N lo.le hi)

theorem explicit_tail_iff_above_202 :
    ExplicitLargeDivisorBound_Above_1e200 ↔ ∀ N : ℕ, 10^202 < N → Window N := by
  constructor
  · intro h N hn
    exact (tail_inequality_iff N _).mp (h N (by omega))
  · intro h N hn
    by_cases hi : N ≤ 10^202
    · exact certified_divisor_tail N hn hi _
    · exact (tail_inequality_iff N _).mpr (h N (by omega))

end Erdos287PrimeTheory
