import Erdos287.Scheme19CoSubsetSparsity
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


variable {E : Type*} {q M L : ℕ} {A : ℝ}

def incident (rows : E → Finset ℕ) (D : Finset E) (q : ℕ) :=
  D.filter (q ∈ rows ·)

def untested (rows : E → Finset ℕ) (site : E → ℕ → ℕ)
    (D : Finset E) (L M q : ℕ) :=
  Icc (L/q+1) (M/q) \ (incident rows D q).image (fun e => site e q)

/-- A cofactor omitted by a pattern is either untested or loses at
least one incident obligation. No injectivity is imposed on the sites. -/
theorem co_hit_deficit [DecidableEq E] (rows : E → Finset ℕ) (site : E → ℕ → ℕ)
    (D : Finset E) (L M q : ℕ) (S : Finset ℕ) :
    (Icc (L/q+1) (M/q) \ S).card + (hits rows site D q S).card ≤
    (incident rows D q).card + (untested rows site D L M q).card := by
  let H := hits rows site D q S
  let J := incident rows D q
  let F := untested rows site D L M q
  let f := fun e => site e q
  have sub : H ⊆ J := by
    intro e he
    obtain ⟨h,k,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h,k⟩
  have v : Icc (L/q+1) (M/q) \ S ⊆ F ∪ (J \ H).image f := by
    intro j hj
    obtain ⟨l,h⟩ := mem_sdiff.mp hj
    by_cases b : j ∈ J.image f
    · obtain ⟨e,he,rfl⟩ := mem_image.mp b
      exact mem_union_right _ (mem_image.mpr ⟨e,mem_sdiff.mpr
        ⟨he,fun bad => h (mem_filter.mp bad).2.2⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨l,b⟩)
  have loss := (card_le_card v).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (f:=f)) _))
  change _ + H.card ≤ J.card + F.card
  have eq := card_sdiff_add_card_eq_card sub
  omega

theorem co_capacity_bound [DecidableEq E] (rows : E → Finset ℕ)
    (site : E → ℕ → ℕ) (D : Finset E)
    {pins : ℕ → Finset ℕ} (h : CoGood A M q) (p : (pins q).Nonempty) :
    capacity rows site (prune (arithOptions L M) pins) D q ≤
      (incident rows D q).card + (untested rows site D L M q).card - (coRadius A M+1) := by
  apply Finset.sup_le
  intro S hs
  obtain ⟨a,b⟩ := mem_filter.mp hs
  have z := (co_good_pattern h (p.mono b) a).2
  have v := co_hit_deficit rows site D L M q S
  omega

end
end Erdos287.Scheme19Row
