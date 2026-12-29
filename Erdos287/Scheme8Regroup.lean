import Erdos287.Scheme7Boxes

/-!
# Regrouping the fourfold Heath–Brown identity

This is a lemma on the normalized exponent simplex. It applies also to
boxes in which a variable is 1 or two variables have the same length.
The non-smooth bound has slack for normalizing by the product of lower
endpoints. No distribution estimate is asserted by the combinatorial step.
-/

namespace Erdos287.Scheme8

open Finset Scheme7

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {smooth : ι → Prop}

private theorem first_crossing {l u : ℝ} (pos : 0 < l)
    (small : ∀ i ∈ s, w i ≤ u-l) (mass : l ≤ ∑ i ∈ s, w i) :
    BoxII s w l u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty] at mass; exact (pos.not_ge mass).elim
  | @insert a t ha ih =>
    rcases le_or_gt l (∑ i ∈ t, w i) with h|h
    · obtain ⟨z,hz,lo,hi⟩ := ih (fun i hi => small i (mem_insert_of_mem hi)) h
      exact ⟨z,hz.trans (subset_insert _ _),lo,hi⟩
    · refine ⟨insert a t, Subset.rfl, mass, ?_⟩
      rw [sum_insert ha]
      linarith [small a (mem_insert_self _ _)]

/-- Regroup using the full width of the Type II interval. A nonsmooth
variable may have any exponent below the Type I threshold. -/
theorem hb4_partition_strictMu {σ u : ℝ} (long : 1/4 < σ) (pos : σ < 1/3)
    (top : 1/4 ≤ u) (width : 2*(1-3*σ) ≤ u)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i < σ) :
    BoxI s w smooth σ ∨ BoxII s w (1-3*σ) u := by
  classical
  by_cases hI : BoxI s w smooth σ
  · exact Or.inl hI
  right
  have cap (i) (hi : i ∈ s) : w i < σ := by
    by_cases smooth_i : smooth i
    · exact lt_of_not_ge (fun he => hI ⟨i,hi,smooth_i,he⟩)
    · exact mu i hi smooth_i
  by_contra fail
  let t := s.filter (fun i => u < w i)
  let v := s.filter (fun i => ¬ u < w i)
  have split : (∑ i ∈ t, w i) + (∑ i ∈ v, w i) = 1 :=
    (sum_filter_add_sum_filter_not s (fun i => u < w i) w).trans total
  have tv : t ⊆ s := filter_subset _ _
  have vv : v ⊆ s := filter_subset _ _
  have card : t.card ≤ 3 := by
    by_contra! big
    have count : (4 : ℝ) ≤ t.card := by exact_mod_cast (show 4 ≤ t.card by omega)
    have nonempty : t.Nonempty := card_pos.mp (by omega)
    have high : (t.card : ℝ)*(1/4) < ∑ i ∈ t, w i := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_lt_sum_of_nonempty nonempty (f := fun _ => (1:ℝ)/4) (g := w)
          (fun i hi => top.trans_lt (mem_filter.mp hi).2))
    have rest : 0 ≤ ∑ i ∈ v, w i := sum_nonneg (fun i hi => nn i (vv hi))
    linarith
  have large : (∑ i ∈ t, w i) ≤ 3*σ := by
    have count : (t.card : ℝ) ≤ 3 := by exact_mod_cast card
    calc
      _ ≤ ∑ _i ∈ t, σ := sum_le_sum (fun i hi => (cap i (tv hi)).le)
      _ = (t.card : ℝ)*σ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count (by linarith)
  have small (i) (hi : i ∈ v) : w i ≤ u-(1-3*σ) := by
    have low : w i < 1-3*σ := by
      by_contra! h
      have hi' : w i ≤ u := le_of_not_gt (mem_filter.mp hi).2
      exact fail ⟨{i},singleton_subset_iff.mpr (vv hi),by simpa only [sum_singleton] using h,by simpa only [sum_singleton] using hi'⟩
    linarith
  obtain ⟨z,hz,lo,hi⟩ := first_crossing (by linarith : 0 < 1-3*σ) small
    (by linarith : 1-3*σ ≤ ∑ i ∈ v, w i)
  exact fail ⟨z,hz.trans vv,lo,hi⟩

/-- The strict bounds give room at the two ends of the simplex. -/
theorem regroup_thresholds {ξ : ℝ} (lo : 49995/100000 ≤ ξ) (hi : ξ ≤ 5455/10000) :
    let σ := (286/1000 : ℝ)+36/100*(ξ-49995/100000)
    26/100 < σ ∧ σ < 1/3 ∧ 2*(1-3*σ) ≤ 29/100 ∧
    1-3*σ ≥ 928/10000 ∧ 1-3*σ ≤ 142/1000 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- The cap 0.26 accommodates the change from log x to the normalized
logarithm of a box with product at least x^(25/26). -/
theorem hb4_at_level_slack {ξ : ℝ} (lo : 49995/100000 ≤ ξ) (hi : ξ ≤ 5455/10000)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 26/100) :
    BoxI s w smooth (286/1000+36/100*(ξ-49995/100000)) ∨
    BoxII s w (1-3*(286/1000+36/100*(ξ-49995/100000))) (29/100) := by
  obtain ⟨lt,gt,width,_⟩ := regroup_thresholds lo hi
  exact hb4_partition_strictMu (by linarith) gt (by norm_num) width nn total
    (fun i hi h => (mu i hi h).trans_lt lt)

/-- Normalized cap without assuming that the product of the lower
endpoints is exactly x. Here X and P denote the two logarithms. -/
theorem hb4_normalized_cap {X P y : ℝ} (p : 0 < P)
    (box : 25*X ≤ 26*P) (truncated : 4*y ≤ X) : y/P ≤ 26/100 := by
  rw [div_le_iff₀ p]
  linarith

end Erdos287.Scheme8
