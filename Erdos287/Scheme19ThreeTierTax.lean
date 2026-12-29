import Erdos287.Scheme19ThreeTierDual
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


variable {M L p : ℕ} {P D : Finset ℕ} {pins : ℕ → Finset ℕ}
    {E : Type*} {rows : E → Finset ℕ} {site : E → ℕ → ℕ}
    {F : Finset E} {w : E → ℝ}

def chargedRows (A : ℝ) (M : ℕ) (P : Finset ℕ) (pins : ℕ → Finset ℕ) :=
  P.filter (fun p => CoGood A M p ∧ (pins p).Nonempty)

theorem tier_score_floor (band : Critical P M) (A : ℝ)
    (hp : p ∈ P) (φ : LinkPrice) {l : ℝ} (lp : 0 ≤ l) (r : ℕ)
    (feasible : (tierRows P F rows site L M pins r p).Nonempty) :
    let a := tierRows P F rows site L M pins r
    tierPeak P F rows site w φ L M l a p +
      (if CoGood A M p ∧ (pins p).Nonempty then l * (((coRadius A M:ℝ)+1)/M) else 0)
      ≤ tierPeak P F rows site w φ L M 0 a p := by
  intro a
  have f : (a p).Nonempty := feasible
  rw [tierPeak,tierPeak,dif_pos f,dif_pos f]
  obtain ⟨U,hu,e⟩ := exists_mem_eq_sup' f (tierScore P F rows site w φ L M l p)
  rw [e]
  apply le_trans _ (le_sup' (tierScore P F rows site w φ L M 0 p) hu)
  have low : (if CoGood A M p ∧ (pins p).Nonempty then l * (((coRadius A M:ℝ)+1)/M) else 0)
      ≤ l * ownCost L M P p U := by
    split
    · next h =>
      rw [owned_cost_high (fun q u => (band _ u).1) hp h.1.2.1]
      have adm := tier_rows_sub P F rows site L M pins r p hu
      exact mul_le_mul_of_nonneg_left ((co_pinned_tax h.1 h.2 ⟨_,adm⟩).trans
        (minCost_le L M adm)) lp
    exact mul_nonneg lp (sum_nonneg fun _ _ => by positivity)
  unfold tierScore
  linarith only [low]

theorem tier_total_tax (band : Critical P M) (A : ℝ)
    (φ : LinkPrice) {l : ℝ} (lp : 0 ≤ l) (r : ℕ)
    (feasible : ∀ p ∈ P, (tierRows P F rows site L M pins r p).Nonempty) :
    let a := tierRows P F rows site L M pins r
    (∑ p ∈ P, tierPeak P F rows site w φ L M l a p) +
      ((chargedRows A M P pins).card:ℝ) * (l * (((coRadius A M:ℝ)+1)/M)) ≤
      ∑ p ∈ P, tierPeak P F rows site w φ L M 0 a p := by
  intro a
  rw [chargedRows,←nsmul_eq_mul,←sum_const,sum_filter,←sum_add_distrib]
  exact sum_le_sum fun p hp => tier_score_floor band A hp φ lp r (feasible p hp)

end
end Erdos287.Scheme19Row
