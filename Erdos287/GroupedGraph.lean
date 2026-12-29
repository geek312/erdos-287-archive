import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Independence and moment extraction for the cyclic groups in Scheme 5. -/
namespace Erdos287.Scheme5

open Finset

/-- An admissible pair is separated by at least `d` steps in both directions. -/
def ValidDiff (G d : ℕ) (g h : Fin G) : Prop :=
  d ≤ Nat.dist g.val h.val ∧ Nat.dist g.val h.val ≤ G - d

/-- For positive `d` this is ordinary independence. At `d=0` the relation has
loops, so the only set avoiding the relation is empty. -/
def Independent {G : ℕ} (d : ℕ) (I : Finset (Fin G)) : Prop :=
  ∀ g ∈ I, ∀ h ∈ I, ¬ ValidDiff G d g h

/-- Measure offsets from the minimum. The possible offsets lie on two arcs.
Folding the far arc back by `G-d` is injective, since a collision would be an edge. -/
theorem cyclic_independence_bound {G d : ℕ} (hG : 2*d ≤ G)
    {I : Finset (Fin G)} (hi : Independent d I) : I.card ≤ d := by
  obtain h | h := I.eq_empty_or_nonempty
  · simp [h]
  let a := I.min' h
  let f (g : Fin G) := if g.val - a.val < d then g.val - a.val
                       else g.val - a.val - (G-d)
  have lo (g : Fin G) (hg : g ∈ I) : a.val ≤ g.val := I.min'_le _ hg
  have ha : a ∈ I := I.min'_mem _
  calc
    I.card ≤ (range d).card := by
      apply card_le_card_of_injOn f
      · intro g hg
        have hl := lo g hg
        have hn := hi a ha g hg
        unfold ValidDiff Nat.dist at hn
        change f g ∈ range d
        rw [mem_range]
        unfold f
        split <;> omega
      · intro g hg k hk he
        have hl := lo g hg
        have hr := lo k hk
        have hg' := hi a ha g hg
        have hk' := hi a ha k hk
        unfold ValidDiff Nat.dist at hg' hk'
        have hn := hi g hg k hk
        unfold ValidDiff Nat.dist at hn
        apply Fin.ext
        unfold f at he
        split_ifs at he <;> omega
    _ = d := card_range _

/-- Within-group ordered pairs, including the diagonal, give the square count. -/
theorem pointwise_moment_bound {G d : ℕ} (hG : 2*d ≤ G) (S : Fin G → ℕ)
    (hi : Independent d (univ.filter fun g => 0 < S g)) :
    (∑ g, S g) ^ 2 ≤ d * ((∑ g, S g) + ∑ g, S g * (S g - 1)) := by
  let I := univ.filter fun g => 0 < S g
  have hcard : I.card ≤ d := cyclic_independence_bound hG hi
  have hs : ∑ g ∈ I, S g = ∑ g, S g := by
    refine sum_subset (subset_univ _) ?_
    intro g hg hn
    simp [I] at hn
    omega
  have heq (g : Fin G) : S g ^ 2 = S g + S g * (S g - 1) := by
    cases S g with
    | zero => decide
    | succ t => simp only [Nat.succ_sub_one]; ring
  have hcs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℕ)) S
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hs] at hcs
  refine hcs.trans (Nat.mul_le_mul hcard ?_)
  rw [← sum_add_distrib]
  simp_rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Strict moment criterion. No normalization of the nonnegative weights is needed. -/
def MomentSurplus {G : ℕ} (d : ℕ) (T : Finset ℕ) (w : ℕ → ℝ) (S : ℕ → Fin G → ℕ) : Prop :=
  (∑ n ∈ T, w n * (↑(∑ g, S n g) : ℝ)) ^ 2 >
  (d : ℝ) * (∑ n ∈ T, w n) *
    (∑ n ∈ T, w n * (↑((∑ g, S n g) + ∑ g, S n g * (S n g - 1)) : ℝ))

theorem pair_of_moment_surplus {G d : ℕ} (hd : 0 < d) (hG : 2 * d ≤ G)
    {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ}
    (hw : ∀ n ∈ T, 0 ≤ w n) (hm : MomentSurplus d T w S) :
    ∃ n ∈ T, ∃ g h : Fin G, g.val < h.val ∧ ValidDiff G d g h ∧ 0 < S n g ∧ 0 < S n h := by
  by_contra hn
  have hi (n : ℕ) (hnT : n ∈ T) : Independent d (univ.filter fun g => 0 < S n g) := by
    intro g hg h hh hv
    have hg' := (mem_filter.mp hg).2
    have hh' := (mem_filter.mp hh).2
    by_cases hlt : g.val < h.val
    · exact hn ⟨n, hnT, g, h, hlt, hv, hg', hh'⟩
    · have hgt : h.val < g.val := by unfold ValidDiff Nat.dist at hv; omega
      exact hn ⟨n, hnT, h, g, hgt, by simpa only [ValidDiff, Nat.dist_comm h.val g.val] using hv,
        hh', hg'⟩
  let a (n : ℕ) := (↑(∑ g, S n g) : ℝ)
  let b (n : ℕ) := (↑((∑ g, S n g) + ∑ g, S n g * (S n g - 1)) : ℝ)
  have bound (n : ℕ) (hnT : n ∈ T) : a n ^ 2 ≤ (d : ℝ) * b n := by
    unfold a b
    exact_mod_cast pointwise_moment_bound hG (S n) (hi n hnT)
  apply (not_lt_of_ge _ hm)
  rw [Finset.mul_sum T w (d : ℝ)]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul T
  · exact fun n hnT => mul_nonneg (Nat.cast_nonneg _) (hw n hnT)
  · exact fun n hnT => mul_nonneg (hw n hnT) (Nat.cast_nonneg _)
  · intro n hnT
    change (w n * a n) ^ 2 ≤ (d * w n) * (w n * b n)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (bound n hnT) (sq_nonneg (w n))).trans_eq (by ring)

end Erdos287.Scheme5
