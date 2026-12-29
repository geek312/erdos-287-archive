import verification.Scheme13Segment

/-! The entries whose reciprocal intervals meet [p,q] form a
consecutive segment. Their total reciprocal mass is at least q-p. -/
namespace Erdos287.Scheme13MassSlice
open Real Finset Scheme13MassBands Scheme13Segment
noncomputable section
set_option maxHeartbeats 1500000

def slice (A : Finset ℕ) (p q : ℝ) :=
  A.filter (fun m => before A m ≤ q ∧ p ≤ through A m)

variable {p q : ℝ} {A : Finset ℕ} {a n : ℕ}

theorem before_mono (A : Finset ℕ) (u : a ≤ n) : before A a ≤ before A n :=
  sum_le_sum_of_subset_of_nonneg (fun _ t => mem_filter.mpr
    ⟨(mem_filter.mp t).1,lt_of_lt_of_le (mem_filter.mp t).2 u⟩) (fun _ _ _ => by positivity)

theorem through_mono (A : Finset ℕ) (u : a ≤ n) : through A a ≤ through A n :=
  sum_le_sum_of_subset_of_nonneg (fun _ t => mem_filter.mpr
    ⟨(mem_filter.mp t).1,le_trans (mem_filter.mp t).2 u⟩) (fun _ _ _ => by positivity)

theorem middle (u : a ∈ slice A p q) (v : n ∈ slice A p q)
    {i : ℕ} (l : a ≤ i) (r : i ≤ n) (hi : i ∈ A) : i ∈ slice A p q :=
  mem_filter.mpr ⟨hi,(before_mono A r).trans (mem_filter.mp v).2.1,
    (mem_filter.mp u).2.2.trans (through_mono A l)⟩

theorem segment (h : IsExceptionalSet A) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    Segment (slice A p q) := by
  obtain ⟨i,hi,l,r⟩ := crossing h hp (pq.trans hq)
  have ne : (slice A p q).Nonempty := ⟨i,mem_filter.mpr ⟨hi,l.trans pq,r⟩⟩
  refine ⟨ne,fun j hj => h.two_le _ (mem_filter.mp hj).1,fun j lo hi => ?_⟩
  have a := (slice A p q).min'_mem ne
  have b := (slice A p q).max'_mem ne
  rcases h.gap_le_two j ((A.min'_le _ (mem_filter.mp a).1).trans lo)
    (hi.trans_le (A.le_max' _ (mem_filter.mp b).1)) with v|v
  · exact Or.inl (middle a b lo hi.le v)
  · exact Or.inr (middle a b (lo.trans (Nat.le_succ _)) hi v)

theorem portion (h : IsExceptionalSet A) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    q-p ≤ ∑ j ∈ slice A p q, (1:ℝ)/j := by
  let S := slice A p q
  have ne : S.Nonempty := (segment h hp pq hq).nonempty
  let a := S.min' ne
  let n := S.max' ne
  obtain ⟨i,hi,l,r⟩ := crossing h hp (pq.trans hq)
  obtain ⟨j,hj,l',r'⟩ := crossing h (hp.trans pq) hq
  have lo : before A a ≤ p :=
    (before_mono A (S.min'_le i (mem_filter.mpr ⟨hi,l.trans pq,r⟩))).trans l
  have up : q ≤ through A n :=
    r'.trans (through_mono A (S.le_max' j (mem_filter.mpr ⟨hj,l',pq.trans r'⟩)))
  let T := A.filter (· ≤ n)
  have u : (∑ m ∈ T with m < a, (1:ℝ)/m) ≤ before A a :=
    sum_le_sum_of_subset_of_nonneg (fun _ t => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp t).1).1,(mem_filter.mp t).2⟩)
      (fun _ _ _ => by positivity)
  have v : (∑ m ∈ T with ¬ m < a, (1:ℝ)/m) ≤ ∑ m ∈ slice A p q, (1:ℝ)/m := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨t,b⟩ := mem_filter.mp hm
    exact middle (S.min'_mem ne) (S.max'_mem ne) (not_lt.mp b) (mem_filter.mp t).2
      (mem_filter.mp t).1
  change q ≤ ∑ m ∈ T, (1:ℝ)/m at up
  rw [← sum_filter_add_sum_filter_not T (· < a)] at up
  linarith only [up,u,v,lo]

theorem span (h : IsExceptionalSet A) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    let S := slice A p q
    let z := segment h hp pq hq
    let a := (S.min' z.nonempty:ℝ)
    let n := (S.max' z.nonempty:ℝ)
    exp (2*(q-p))*(a-1)^2 < n*(2*(a-1)+2*S.card-n) :=
  quadratic (segment h hp pq hq) (portion h hp pq hq)

end
end Erdos287.Scheme13MassSlice
