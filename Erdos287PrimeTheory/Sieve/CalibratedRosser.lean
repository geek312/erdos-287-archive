import Erdos287PrimeTheory.Sieve.ContinuousRosser

/-! Rosser parameter checks for the two different ranges used in the project.
These are local sieve bounds. No level of distribution is inferred here. -/

namespace Erdos287PrimeTheory.CalibratedRosser
open Finset Filter Chen.LinearSieve Erdos287PrimeTheory.ContinuousRosser
open scoped Topology

/-- At the 3/11 cutoff the limiting sieve parameter is in the initial
lower branch. This is a statement about the sieve weights alone. -/
theorem lower_three_elevenths :
    let s := ((4:ℝ)/7)/(3/11)
    let P := fun n : ℕ => (Icc 3 n).filter Nat.Prime
    lowerInitial s ≤ liminf (fun n : ℕ =>
      rosserEval (P n) primeDensity (n + 1) false ((n:ℝ)^s) /
        sieveProduct (P n) primeDensity (n + 1)) atTop := by
  exact ContinuousRosser.lower_rosser_liminf (s := ((4:ℝ)/7)/(3/11))
    (by norm_num) (by norm_num)

/-- At the square-root cutoff the same nominal level gives 8/7.
Here the available calibrated statement is an upper sieve. -/
theorem upper_at_square_root (ε : ℝ) (he : 0 < ε) :
    let s := ((4:ℝ)/7)/(1/2)
    ∀ᶠ z : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      rosserEval P primeDensity (z + 1) true ((z:ℝ)^s) ≤
        sieveProduct P primeDensity (z + 1) * (upperInitial s + ε) := by
  intro s
  filter_upwards [ContinuousRosser.upper_rosser_power_uniform ε he] with z h
  exact h s (by norm_num [s]) (by norm_num [s])

/-- A lower-sieve parameter above two forces a cutoff below the
square root at every level at most one. -/
theorem lower_cutoff_barrier {α θ : ℝ} (pos : 0 < α) (top : θ ≤ 1)
    (lower : 2 < θ / α) : α < 1/2 := by
  linarith [(lt_div_iff₀ pos).mp lower]

theorem strict_slack_three_elevenths {ε : ℝ} :
    (2 : ℝ) < (4/7-ε)/(3/11) ↔ ε < 2/77 := by
  constructor <;> intro h <;> linarith

end Erdos287PrimeTheory.CalibratedRosser
