import Erdos287.Scheme19ThreeTierTax
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


/-- All relevant primes can be used at once, without separating the
medium rows into pairwise-disjoint families. -/
def allTierPrimes (M : ℕ) := (Icc 1 M).filter fun p => p.Prime ∧ M < p^3

theorem all_tier_critical (M : ℕ) : Critical (allTierPrimes M) M :=
  fun _ h => (mem_filter.mp h).2

variable {M L : ℕ} {P D : Finset ℕ} {pins : ℕ → Finset ℕ}
    {E : Type*} {rows : E → Finset ℕ} {site : E → ℕ → ℕ}
    {F : Finset E} {w : E → ℝ}

/-- The arithmetic form. Each local maximum uses carry-compatible
patterns and simultaneous pruning. The second inequality quantifies the
high-row loss even in a system which also contains medium primes. -/
theorem three_tier_coupling (band : Critical P M) (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty)
    {t : ℕ} (ht : 0 < t) (small : t^2 < M)
    (forced : ∀ p ∈ P, ∀ j ∈ pins p, EntropyPin M t p j)
    (edges : ArithmeticEdges M id rows site) (scope : F.biUnion rows ⊆ P)
    (nw : ∀ e ∈ F, 0 ≤ w e) (φ : LinkPrice) {l Rlow : ℝ} (lp : 0 ≤ l)
    (budget : Rlow ≤ reciprocalMass (lowSites L M D P)) (r : ℕ) (A : ℝ) :
    let a := tierRows P F rows site L M pins r
    (∀ p ∈ P, (a p).Nonempty) ∧
    (∑ e ∈ F, w e) - l * (reciprocalMass (Ioc L M) - 1 - Rlow) ≤
      ∑ p ∈ P, tierPeak P F rows site w φ L M l a p ∧
    (∑ p ∈ P, tierPeak P F rows site w φ L M l a p) +
      ((chargedRows A M P pins).card:ℝ) * (l * (((coRadius A M:ℝ)+1)/M)) ≤
      ∑ p ∈ P, tierPeak P F rows site w φ L M 0 a p := by
  have f : ∀ p ∈ P, pins p ⊆ cofactorSet D p :=
    fun p hp j hj => entropy_pin ok hm ht small (band p hp).1.pos (forced p hp j hj)
  have cover := tier_arithmetic_cover ok hm edges scope
  obtain ⟨feasible,dual⟩ := tier_priced_dual band ok hm hl f cover nw φ lp budget r
  exact ⟨feasible,dual,tier_total_tax band A φ lp r feasible⟩

end
end Erdos287.Scheme19Row
