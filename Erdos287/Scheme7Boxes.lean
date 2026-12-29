import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Heath--Brown exponent boxes for the eleven-group test

All variables, including repeated lengths, are indexed separately.
We state a three-smooth-factor alternative when the Type II strip
allows direct packing. Narrower strips have their own residual cases.
The designation of a factor as smooth is an explicit predicate.
-/

namespace Erdos287.Scheme7
open Finset

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {smooth : ι → Prop}

/-- One long smooth factor. -/
def BoxI (s : Finset ι) (w : ι → ℝ) (smooth : ι → Prop) (m : ℝ) : Prop :=
  ∃ i ∈ s, smooth i ∧ m ≤ w i

/-- A subproduct in the Type II strip. -/
def BoxII (s : Finset ι) (w : ι → ℝ) (l u : ℝ) : Prop :=
  ∃ t ⊆ s, l ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ u

private theorem pack {l u : ℝ} (pos : 0 < l)
    (bound : ∀ i ∈ s, w i ≤ u-l) (mass : l ≤ ∑ i ∈ s, w i) : BoxII s w l u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at mass; linarith
  | @insert i t hi ih =>
    by_cases ht : l ≤ ∑ j ∈ t, w j
    · obtain ⟨a,ha,lo,up⟩ := ih (fun j hj => bound j (mem_insert_of_mem hj)) ht
      exact ⟨a, ha.trans (subset_insert _ _),lo,up⟩
    · refine ⟨insert i t, Subset.rfl, mass, ?_⟩
      rw [sum_insert hi]
      linarith [bound i (mem_insert_self _ _)]

private theorem sum_cap {u : ℝ} (bound : ∀ i ∈ s, w i ≤ u) :
    ∑ i ∈ s, w i ≤ s.card * u := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum bound : ∑ i ∈ s, w i ≤ ∑ _i ∈ s, u)

private theorem no_mid {l u : ℝ} (no : ¬BoxII s w l u)
    (i : ι) (hi : i ∈ s) (lo : l ≤ w i) : u < w i := by
  by_contra! up
  exact no ⟨{i}, singleton_subset_iff.mpr hi, by simpa, by simpa⟩

private theorem long_limit {m : ℝ} (hm : 1/8 < m)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 1/8) (no : ¬BoxI s w smooth m)
    (i : ι) (hi : i ∈ s) : w i < m := by
  by_cases h : smooth i
  · exact lt_of_not_ge (fun hw => no ⟨i, hi, h, hw⟩)
  · exact (mu i hi h).trans_lt hm

/-- In particular this applies to [0.115,0.25] and m = 0.35.
The remaining three factors are smooth and have total mass above 0.885. -/
theorem box_partition_triple {l u m : ℝ}
    (pos : 0 < l) (width : 2*l ≤ u) (top : 1/4 ≤ u)
    (hm : 1/8 < m) (fit : 2*m+l ≤ 1)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 1/8) :
    BoxI s w smooth m ∨ BoxII s w l u ∨
      ∃ t ⊆ s, t.card = 3 ∧ 1-l < ∑ i ∈ t, w i ∧
        ∀ i ∈ t, smooth i ∧ u < w i ∧ w i < m := by
  classical
  by_cases iCase : BoxI s w smooth m
  · exact Or.inl iCase
  by_cases iiCase : BoxII s w l u
  · exact Or.inr (Or.inl iiCase)
  let t := s.filter fun i => l ≤ w i
  let v := s.filter fun i => ¬ l ≤ w i
  have part : (∑ i ∈ t, w i) + (∑ i ∈ v, w i) = 1 :=
    (sum_filter_add_sum_filter_not s (fun i => l ≤ w i) w).trans total
  have low : ∑ i ∈ v, w i < l := by
    by_contra! big
    have sm (i) (hi : i ∈ v) : w i ≤ u-l := by
      have h := (mem_filter.mp hi).2
      linarith
    obtain ⟨a,ha,h1,h2⟩ := pack pos sm big
    exact iiCase ⟨a,ha.trans (filter_subset _ _),h1,h2⟩
  have bnd (i) (hi : i ∈ t) : smooth i ∧ u < w i ∧ w i < m := by
    obtain ⟨hs,hl⟩ := mem_filter.mp hi
    have lower := no_mid iiCase i hs hl
    refine ⟨?_, lower, long_limit hm mu iCase i hs⟩
    by_contra bad
    linarith [mu i hs bad]
  have min : 3 ≤ t.card := by
    by_contra! small
    have cap := sum_cap (s := t) (w := w) (u := m) (fun i hi => (bnd i hi).2.2.le)
    have ct : (t.card : ℝ) ≤ 2 := by exact_mod_cast (show t.card ≤ 2 by omega)
    linarith [mul_le_mul_of_nonneg_right ct (show 0 ≤ m by linarith)]
  have max : t.card ≤ 3 := by
    by_contra! big
    have nonempty : t.Nonempty := card_pos.mp (by omega)
    have cap : (t.card : ℝ) * (1/4) < ∑ i ∈ t, w i := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_lt_sum_of_nonempty nonempty (f := fun _ => (1:ℝ)/4) (g := w)
          fun i hi => top.trans_lt (bnd i hi).2.1)
    have ct : (4 : ℝ) ≤ t.card := by exact_mod_cast (show 4 ≤ t.card by omega)
    have vv : 0 ≤ ∑ i ∈ v, w i :=
      sum_nonneg fun i hi => nn i (mem_filter.mp hi).1
    linarith
  exact Or.inr (Or.inr ⟨t,filter_subset _ _,le_antisymm max min, by linarith, bnd⟩)

/-- For the narrow proposed strip the residual need not contain two smooth
factors. If this happens, at least two medium factors carry mass > 0.44. -/
theorem box_partition_narrow {cap : ℝ} (hcap : cap ≤ 1/4)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ cap) :
    BoxI s w smooth (19/50) ∨ BoxII s w (18/100) (21/100) ∨
    (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ smooth i ∧ smooth j ∧
      cap < w i ∧ w i < 19/50 ∧ cap < w j ∧ w j < 19/50) ∨
    (∃ t ⊆ s, 2 ≤ t.card ∧ t.card ≤ 33 ∧ 44/100 < ∑ i ∈ t, w i ∧
      ∀ i ∈ t, 3/100 < w i ∧ w i ≤ cap) := by
  classical
  by_cases iCase : BoxI s w smooth (19/50)
  · exact Or.inl iCase
  by_cases iiCase : BoxII s w (18/100) (21/100)
  · exact Or.inr (Or.inl iiCase)
  
  have upper (i : ι) (hi : i ∈ s) : w i < 19/50 := by
    by_cases h : smooth i
    · exact lt_of_not_ge (fun hw => iCase ⟨i, hi, h, hw⟩)
    · linarith [mu i hi h]
  let big := s.filter fun i => cap < w i
  let rest := s.filter fun i => ¬ cap < w i
  let t := rest.filter fun i => 3/100 < w i
  let v := rest.filter fun i => ¬ 3/100 < w i
  have part : (∑ i ∈ big, w i) + (∑ i ∈ rest, w i) = 1 :=
    (sum_filter_add_sum_filter_not s (fun i => cap < w i) w).trans total
  have part' : (∑ i ∈ t, w i) + (∑ i ∈ v, w i) = ∑ i ∈ rest, w i :=
    sum_filter_add_sum_filter_not rest (fun i => 3/100 < w i) w
  have vs : v ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
  have ts : t ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
  have low : ∑ i ∈ v, w i < 18/100 := by
    by_contra! high
    have sm (i) (hi : i ∈ v) : w i ≤ 21/100 - 18/100 := by
      have := (mem_filter.mp hi).2
      linarith
    obtain ⟨a,ha,h1,h2⟩ := pack (by norm_num) sm high
    exact iiCase ⟨a,ha.trans vs,h1,h2⟩
  right; right
  by_cases hb : big.card ≤ 1
  · right
    have bs : (big.card : ℝ) ≤ 1 := by exact_mod_cast hb
    have bmass := sum_cap (s := big) (w := w) (u := 19/50)
      (fun i hi => (upper i (mem_filter.mp hi).1).le)
    have tbound (i : ι) (hi : i ∈ t) : 3/100 < w i ∧ w i ≤ cap := by
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      exact ⟨h', le_of_not_gt (mem_filter.mp h).2⟩
    have tmass : 44/100 < ∑ i ∈ t, w i := by linarith
    refine ⟨t,ts,?_,?_,tmass,tbound⟩
    · have tt := sum_cap (s := t) (w := w) (u := 1/4) (fun i hi => (tbound i hi).2.trans hcap)
      by_contra! h
      have ct : (t.card : ℝ) ≤ 1 := by exact_mod_cast (show t.card ≤ 1 by omega)
      linarith
    · have tt : (t.card : ℝ) * (3/100) ≤ ∑ i ∈ t, w i := by
        simpa only [sum_const,nsmul_eq_mul] using
          (sum_le_sum (s := t) (f := fun _ => (3:ℝ)/100) (g := w)
            fun i hi => (tbound i hi).1.le)
      have upper := sum_le_sum_of_subset_of_nonneg (f := w) ts (fun i hi _ => nn i hi)
      by_contra! h
      have ct : (34:ℝ) ≤ t.card := by exact_mod_cast (show 34 ≤ t.card by omega)
      linarith
  · left
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge hb)
    obtain ⟨is,iw⟩ := mem_filter.mp hi
    obtain ⟨js,jw⟩ := mem_filter.mp hj
    exact ⟨i,is,j,js,ne,by by_contra x; linarith [mu i is x],
      by by_contra x; linarith [mu j js x],iw,upper i is,jw,upper j js⟩

/-- Eight Möbius entries exhaust the mass. All zero-size smooth entries
may be suppressed, so an I₂ estimate alone does not close this partition. -/
theorem narrow_obstruction :
    let w := fun _ : Fin 8 => (1 : ℝ)/8
    (∑ i, w i) = 1 ∧ ¬BoxII univ w (18/100) (21/100) := by
  dsimp
  constructor
  · norm_num
  · rintro ⟨t,_,lo,hi⟩
    simp only [sum_const,nsmul_eq_mul] at lo hi
    rcases le_or_gt t.card 1 with h|h
    · have ct : (t.card : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    · have ct : (2 : ℝ) ≤ t.card := by exact_mod_cast (show 2 ≤ t.card by omega)
      linarith


set_option maxHeartbeats 500000 in
/-- For the strip [0.14,0.26] a residual pair has one exponent above
0.26 and the other above 0.13. Both factors must be smooth. -/
theorem box_partition_wide
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 1/8) :
    BoxI s w smooth (35/100) ∨ BoxII s w (14/100) (26/100) ∨
    (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ smooth i ∧ smooth j ∧
      26/100 < w i ∧ w i < 35/100 ∧ 13/100 < w j ∧ w j < 35/100) := by
  classical
  by_cases iCase : BoxI s w smooth (35/100)
  · exact Or.inl iCase
  by_cases iiCase : BoxII s w (14/100) (26/100)
  · exact Or.inr (Or.inl iiCase)
  have cap := long_limit (by norm_num : (1:ℝ)/8 < 35/100) mu iCase
  let t := s.filter fun i => 12/100 < w i
  let v := s.filter fun i => ¬ 12/100 < w i
  have ts : t ⊆ s := filter_subset _ _
  have vs : v ⊆ s := filter_subset _ _
  have part : (∑ i ∈ t, w i) + (∑ i ∈ v, w i) = 1 :=
    (sum_filter_add_sum_filter_not s (fun i => 12/100 < w i) w).trans total
  have tiny (i : ι) (hi : i ∈ v) : w i ≤ 12/100 := le_of_not_gt (mem_filter.mp hi).2
  have low : ∑ i ∈ v, w i < 14/100 := by
    by_contra! high
    have sm (i) (hi : i ∈ v) : w i ≤ 26/100 - 14/100 := by linarith [tiny i hi]
    obtain ⟨a,ha,h1,h2⟩ := pack (by norm_num) sm high
    exact iiCase ⟨a,ha.trans vs,h1,h2⟩
  have nmin : 3 ≤ t.card := by
    have tmass := sum_cap (s := t) (w := w) (u := 35/100) fun i hi => (cap i (ts hi)).le
    by_contra! h
    have ct : (t.card : ℝ) ≤ 2 := by exact_mod_cast (show t.card ≤ 2 by omega)
    linarith
  have paired (i j : ι) (hi : i ∈ t) (hj : j ∈ t) (ne : i ≠ j) : 26/100 < w i + w j := by
    by_contra! small
    have sub : ({i,j} : Finset ι) ⊆ s := insert_subset (ts hi) (singleton_subset_iff.mpr (ts hj))
    have su : ∑ k ∈ ({i,j} : Finset ι), w k = w i + w j := by simp [ne]
    exact iiCase ⟨_,sub, by rw [su]; linarith [(mem_filter.mp hi).2, (mem_filter.mp hj).2],
      by rw [su]; exact small⟩
  obtain ⟨a,ha⟩ : t.Nonempty := card_pos.mp (by omega)
  have nmax : t.card ≤ 7 := by
    by_contra! high
    have minMass (i : ι) (hi : i ∈ t) (rest : ∀ j ∈ t.erase i, 13/100 ≤ w j) : False := by
      have ze : (t.erase i).card + 1 = t.card := card_erase_add_one hi
      have ct : (7:ℝ) ≤ (t.erase i).card := by
        exact_mod_cast (show 7 ≤ (t.erase i).card by omega)
      have m : ((t.erase i).card : ℝ) * (13/100) ≤ ∑ j ∈ t.erase i, w j := by
        simpa only [sum_const,nsmul_eq_mul] using
          (sum_le_sum rest : ∑ _j ∈ t.erase i, (13:ℝ)/100 ≤ ∑ j ∈ t.erase i, w j)
      have upper := sum_le_sum_of_subset_of_nonneg (f := w) ts (fun j hj _ => nn j hj)
      linarith [sum_erase_add t w hi, (mem_filter.mp hi).2]
    by_cases h : ∀ i ∈ t, 13/100 ≤ w i
    · exact minMass a ha (fun i hi => h i (mem_erase.mp hi).2)
    push Not at h
    obtain ⟨i,hi,sm⟩ := h
    exact minMass i hi fun j hj => by
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      linarith [paired j i hj hi ne]
  have one : ∃ i ∈ t, 26/100 < w i := by
    by_contra! small
    have sm (i) (hi : i ∈ t) : w i < 14/100 :=
      lt_of_not_ge (fun lo => (small i hi).not_gt (no_mid iiCase i (ts hi) lo))
    have tail : w a + ∑ i ∈ v, w i < 14/100 := by
      by_contra! top
      have width (i) (hi : i ∈ v) : w i ≤ (26/100-w a)-(14/100-w a) := by
        linarith [tiny i hi]
      obtain ⟨b,hb,h1,h2⟩ :=
        pack (by linarith [sm a ha]) width (by linarith)
      have hn : a ∉ b := fun h => (mem_filter.mp (hb h)).2 (mem_filter.mp ha).2
      apply iiCase
      refine ⟨insert a b,insert_subset (ts ha) (hb.trans vs),?_,?_⟩ <;>
        rw [sum_insert hn] <;> linarith
    have ze : (t.erase a).card + 1 = t.card := card_erase_add_one ha
    have ct : ((t.erase a).card : ℝ) ≤ 6 := by
      exact_mod_cast (show (t.erase a).card ≤ 6 by omega)
    have tmass := sum_cap (s := t.erase a) (w := w) (u := 14/100)
      (fun i hi => (sm i (mem_erase.mp hi).2).le)
    linarith [sum_erase_add t w ha]
  obtain ⟨i,hi,wi⟩ := one
  have ze : (t.erase i).card + 1 = t.card := card_erase_add_one hi
  obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp (show 1 < (t.erase i).card by omega)
  obtain ⟨jn,hj⟩ := mem_erase.mp hj
  obtain ⟨kn,hk⟩ := mem_erase.mp hk
  have other : ∃ j ∈ t, i ≠ j ∧ 13/100 < w j := by
    by_cases h : 13/100 < w j
    · exact ⟨j,hj,jn.symm,h⟩
    exact ⟨k,hk,kn.symm,by linarith [paired j k hj hk ne]⟩
  obtain ⟨b,hb,ib,wb⟩ := other
  exact Or.inr (Or.inr ⟨i,ts hi,b,ts hb,ib,
    by by_contra x; linarith [mu i (ts hi) x],
    by by_contra x; linarith [mu b (ts hb) x],wi,cap i (ts hi),wb,cap b (ts hb)⟩)

end Erdos287.Scheme7
