import Erdos287.Scheme14Retention

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
open private event extract cardinality from Erdos287.Scheme14Retention
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

abbrev Edge (G m : ℕ) := (Fin G × Fin m) × (Fin G × Fin m)
def eligible (d : ℕ) (e : Edge G m) :=
  e.1.1.val < e.2.1.val ∧ ValidDiff G d e.1.1 e.2.1
def candidates (d G m : ℕ) : Finset (Edge G m) := univ.filter (eligible d)

def primePair (A : Fin G × Fin m → ℕ) (e : Edge G m) (n : ℕ) :=
  Nat.Prime (A e.1*n+1) ∧ Nat.Prime (A e.2*n+1)

def score (A : Fin G × Fin m → ℕ) (T : Finset ℕ) (w : ℕ → ℝ) (e : Edge G m) :=
  ∑ n ∈ T with primePair A e n, w n

variable {E : Finset (Edge G m)}

theorem score_nonneg (hw : ∀ n ∈ T, 0 ≤ w n) (A : Fin G × Fin m → ℕ)
    (e : Edge G m) : 0 ≤ score A T w e :=
  sum_nonneg fun n hn => hw n (mem_filter.mp hn).1

/-- Count active admissible pairs, with their exact trial weights. -/
theorem cyclic_pair_cover (hd : 0 < d) (hg : 2*d ≤ G)
    (hw : ∀ n ∈ T, 0 ≤ w n) (A : Fin G × Fin m → ℕ) :
    (∑ n ∈ useful d T (count A), w n) ≤ ∑ e ∈ candidates d G m, score A T w e := by
  simp only [useful,score,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  by_cases h : d < (active (count A n)).card
  · obtain ⟨e,lt,valid,pr⟩ := extract hd hg n
      (show n ∈ useful d T (count A) from mem_filter.mpr ⟨hn,h⟩)
    have good : primePair A e n := pr
    rw [if_pos h]
    have em : e ∈ candidates d G m := mem_filter.mpr ⟨mem_univ _,lt,valid⟩
    apply le_trans _ (single_le_sum (fun i _ => ?_) em)
    · rw [if_pos good]
    · split
      · exact hw n hn
      · exact le_rfl
  rw [if_neg h]
  apply sum_nonneg
  intro e _
  split
  · exact hw n hn
  · exact le_rfl

theorem weighted_missing_loss (hd : 0 < d) (hg : 2*d ≤ G)
    (hw : ∀ n ∈ T, 0 ≤ w n) (sub : E ⊆ candidates d G m)
    (A : Fin G × Fin m → ℕ) :
    (∑ n ∈ useful d T (count A), w n) ≤
      (∑ e ∈ candidates d G m \ E, score A T w e) + ∑ e ∈ E, score A T w e := by
  rw [sum_sdiff sub]
  exact cyclic_pair_cover hd hg hw A

/-- A usable edge with a quantitative weighted lower bound. -/
theorem sparse_popular (hd : 0 < d) (hg : 2*d ≤ G)
    (hw : ∀ n ∈ T, 0 ≤ w n) (sub : E ⊆ candidates d G m)
    (hp : 0 < ∑ n ∈ T, w n) (ap : 0 < a)
    (diff : a * (∑ n ∈ T, w n) + ∑ e ∈ candidates d G m \ E, score A T w e ≤
      ∑ n ∈ useful d T (count A), w n) :
    ∃ e ∈ E, a * (∑ n ∈ T, w n) ≤ (E.card:ℝ) * score A T w e := by
  have hb : a * (∑ n ∈ T, w n) ≤ ∑ e ∈ E, score A T w e :=
    le_of_add_le_add_right (diff.trans
      ((weighted_missing_loss hd hg hw sub A).trans_eq (add_comm _ _)))
  have ne : E.Nonempty := by
    by_contra! e
    rw [e,sum_empty] at hb
    exact (mul_pos ap hp).not_ge hb
  obtain ⟨e,he,top⟩ := E.exists_mem_eq_sup' ne (score A T w)
  refine ⟨e,he,hb.trans ?_⟩
  rw [←top,←nsmul_eq_mul]
  exact sum_le_card_nsmul E _ _ (fun i hi => le_sup' _ hi)

/-- On a single fixed selected pair, Cauchy converts the retained mass to a count. -/
theorem sparse_quantity (hd : 0 < d) (hg : 2*d ≤ G)
    (hw : ∀ n ∈ T, 0 ≤ w n) (sub : E ⊆ candidates d G m)
    (hp : 0 < ∑ n ∈ T, w n) (ap : 0 < a)
    (diff : a * (∑ n ∈ T, w n) + ∑ e ∈ candidates d G m \ E, score A T w e ≤
      ∑ n ∈ useful d T (count A), w n)
    {M Z : ℝ} (mp : 0 < M)
    (squares : M * (∑ n ∈ T, w n ^ 2) ≤ Z * (∑ n ∈ T, w n)^2) :
    ∃ e ∈ E, ∃ U : Finset ℕ, U ⊆ T ∧ (∀ n ∈ U, primePair A e n) ∧
      (a / E.card)^2 * M ≤ Z * U.card := by
  obtain ⟨e,he,s⟩ := sparse_popular hd hg hw sub hp ap diff
  have cp : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr ⟨e,he⟩)
  let U := T.filter (primePair A e)
  refine ⟨e,he,U,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  have b : a / E.card * (∑ n ∈ T, w n) ≤ ∑ n ∈ U, w n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ cp,mul_comm _ (E.card:ℝ)]
    exact s
  simpa only [mul_one] using cardinality (Z:=1) (filter_subset _ _) hp
    (div_pos ap cp) mp b (by simpa only [mul_one] using squares)

end
end Erdos287.Scheme18Sparse

