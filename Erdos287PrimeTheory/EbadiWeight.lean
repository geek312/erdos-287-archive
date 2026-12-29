import Erdos287PrimeTheory.ChenMobius287

namespace Erdos287PrimeTheory.Fusion
open Finset Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000



open private high from Erdos287PrimeTheory.DyadicChen

def below (N m : ℕ) : Finset ℕ :=
  (m.primeFactorsList.dedup.filter (fun p => decide (¬ (decide (Y N ≤ p^3)) = true))).toFinset

def marks (N m : ℕ) := (below N m).filter fun p => 2*N ≤ p^9

theorem below_eq_charge (N m : ℕ) : (below N m).card = charge (Y N) m := by
  unfold below
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _ |>.filter _),← List.countP_eq_length_filter]
  have l := List.length_eq_countP_add_countP (fun p => decide (Y N ≤ p^3))
    (l:=m.primeFactorsList.dedup)
  unfold charge high
  dsimp only
  rw [l, Nat.add_sub_cancel_left]

def chenWeight (N : ℕ) (lo : ℕ → ℝ) (hi : ℕ → ℕ → ℝ) (m : ℕ) :=
  lo m - (∑ p ∈ marks N m, hi p (m/p))/2

theorem weight_majorant {N m : ℕ} {lo : ℕ → ℝ} {hi : ℕ → ℕ → ℝ}
    (low : lo m ≤ ind (rough N m))
    (highs : ∀ p ∈ marks N m, ind (rough N m) ≤ hi p (m/p)) :
    chenWeight N lo hi m ≤ upper N m := by
  have a := sum_le_sum highs
  rw [sum_const,nsmul_eq_mul] at a
  by_cases hr : rough N m
  · have e : marks N m = below N m := by
      refine filter_true_of_mem ?_
      intro p hp
      have h := List.mem_filter.mp (List.mem_toFinset.mp hp)
      exact hr p (List.mem_dedup.mp h.1)
    simp only [ind,if_pos hr] at low a
    rw [e,below_eq_charge] at a
    unfold chenWeight
    rw [upper, if_pos hr,e]
    linarith
  · simp only [ind,if_neg hr] at low a
    unfold chenWeight
    rw [upper,if_neg hr]
    linarith

theorem double_sieve_master (N : ℕ) (n : 0 < N) (lo : ℕ → ℝ) (hi : ℕ → ℕ → ℝ)
    (a : ∀ q ∈ band N, lo (companion q) ≤ ind (rough N (companion q)))
    (b : ∀ q ∈ band N, ∀ p ∈ marks N (companion q),
      ind (rough N (companion q)) ≤ hi p (companion q/p)) :
    (T₁ N (chenWeight N lo hi) - triples N - T₂ N (chenWeight N lo hi))/2 -
      (2*(N:ℝ))^(8/9:ℝ) ≤ (primePairSet N).card :=
  chen_mobius_master N n _ (fun q h => weight_majorant (a q h) (b q h))

end
end Erdos287PrimeTheory.Fusion
