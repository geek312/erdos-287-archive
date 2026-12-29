import Erdos287.Scheme19CarryInterface
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


open Scheme17Hyper

abbrev LinkPrice := ℕ → ℕ → Finset ℕ → ℝ

/-- A directed price on the entire subset of common cofactors. -/
def netPrice (P : Finset ℕ) (φ : LinkPrice) (p : ℕ) (U : Finset ℕ) :=
  ∑ q ∈ P, (φ p q (linkView p q U) - φ q p (linkView p q U))

variable {M L : ℕ} {P : Finset ℕ} {S : ℕ → Finset ℕ}

theorem net_price_sum (P : Finset ℕ) (φ : LinkPrice) (S : ℕ → Finset ℕ) :
    ∑ p ∈ P, netPrice P φ p (S p) =
    (∑ p ∈ P, ∑ q ∈ P, φ p q (linkView p q (S p))) -
      ∑ p ∈ P, ∑ q ∈ P, φ p q (linkView q p (S q)) := by
  unfold netPrice
  simp_rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]

theorem net_price_zero
    (links : ∀ p ∈ P, ∀ q ∈ P, linkView p q (S p) = linkView q p (S q))
    (φ : LinkPrice) : ∑ p ∈ P, netPrice P φ p (S p) = 0 := by
  rw [net_price_sum,sub_eq_zero]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q hq =>
    congrArg (φ p q) (links p hp q hq)

/-- Vanishing for every price characterizes full pairwise agreement,
including correlations within a single link. -/
theorem net_price_complete
    (h : ∀ φ : LinkPrice, ∑ p ∈ P, netPrice P φ p (S p) = 0) :
    ∀ p ∈ P, ∀ q ∈ P, linkView p q (S p) = linkView q p (S q) := by
  intro p hp q hq
  let T := linkView p q (S p)
  let φ : LinkPrice := fun i j U =>
    if i = p then if j = q then if U = T then 1 else 0 else 0 else 0
  have t := h φ
  rw [net_price_sum,sub_eq_zero] at t
  have eval (F : ℕ → ℕ → Finset ℕ) :
      (∑ i ∈ P, ∑ j ∈ P, φ i j (F i j)) = if F p q = T then 1 else 0 := by
    rw [sum_eq_single_of_mem p hp]
    · rw [sum_eq_single_of_mem q hq]
      · simp [φ]
      intro j _ ne
      simp [φ,ne]
    intro i _ ne
    simp [φ,ne]
  rw [eval (fun i j => linkView i j (S i)),eval (fun i j => linkView j i (S j))] at t
  by_contra ne
  simp [T,Ne.symm ne] at t

theorem net_price_glue_iff (band : Critical P M)
    (valid : ∀ p ∈ P, S p ⊆ Icc (L/p+1) (M/p)) :
    (∀ φ : LinkPrice, ∑ p ∈ P, netPrice P φ p (S p) = 0) ↔
      ∃ D : Finset ℕ, ∀ p ∈ P, Projects p (S p) D := by
  rw [←tier_gluing_iff band S valid]
  exact ⟨net_price_complete,net_price_zero⟩

end
end Erdos287.Scheme19Row
