import Erdos287.Scheme19ThreeTierRows
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


variable {M L : ℕ} {P D : Finset ℕ} {pins : ℕ → Finset ℕ}
    {E : Type*} {rows : E → Finset ℕ} {site : E → ℕ → ℕ}
    {F : Finset E} {w : E → ℝ}

def tierScore (P : Finset ℕ) (F : Finset E) (rows : E → Finset ℕ)
    (site : E → ℕ → ℕ) (w : E → ℝ) (φ : LinkPrice) (L M : ℕ) (l : ℝ)
    (p : ℕ) (U : Finset ℕ) :=
  (∑ e ∈ hits rows site F p U, w e) - l * ownCost L M P p U + netPrice P φ p U

def tierPeak (P : Finset ℕ) (F : Finset E) (rows : E → Finset ℕ)
    (site : E → ℕ → ℕ) (w : E → ℝ) (φ : LinkPrice) (L M : ℕ) (l : ℝ)
    (a : ℕ → Finset (Finset ℕ)) (p : ℕ) :=
  if h : (a p).Nonempty then (a p).sup' h (tierScore P F rows site w φ L M l p) else 0

theorem tier_covered_weight (prime : ∀ p ∈ P, Nat.Prime p)
    (inc : Covers D P rows site F) (nw : ∀ e ∈ F, 0 ≤ w e) :
    (∑ e ∈ F, w e) ≤ ∑ p ∈ P, ∑ e ∈ hits rows site F p (cofactorSet D p), w e := by
  simp only [hits,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  obtain ⟨p,hp,r,h⟩ := inc e he
  have present := (mem_cofactorSet (prime p hp).pos).mpr h
  apply le_trans _ (single_le_sum (fun j _ => ?_) hp)
  · rw [if_pos (And.intro r present)]
  split
  · exact nw e he
  exact le_rfl

theorem tier_arithmetic_cover (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (edges : ArithmeticEdges M id rows site)
    (scope : F.biUnion rows ⊆ P) : Covers D P rows site F := by
  intro e he
  obtain ⟨p,hp,q,hq,m,hi,link⟩ := edges e
  have hit := high_hit ok hm hi
  have both : site e p * p ∈ D ∨ site e q * q ∈ D := by
    change Scheme9Paths.Connects m (site e p * p) (site e q * q) at link
    rcases link with ⟨x,y⟩|⟨y,x⟩
    · rwa [x,y]
    · rw [x,y];exact hit.symm
  rcases both with x|y
  · exact ⟨p,scope (mem_biUnion.mpr ⟨e,he,hp⟩),hp,x⟩
  exact ⟨q,scope (mem_biUnion.mpr ⟨e,he,hq⟩),hq,y⟩

/-- Arbitrary nonlinear prices on each shared projection, alongside a
nonnegative reciprocal-mass multiplier. The set P need not be disjoint in
its multiples, and may contain every prime above the cube root. -/
theorem tier_priced_dual (band : Critical P M) (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty)
    (forces : ∀ p ∈ P, pins p ⊆ cofactorSet D p)
    (inc : Covers D P rows site F) (nw : ∀ e ∈ F, 0 ≤ w e)
    (φ : LinkPrice) {l Rlow : ℝ} (lp : 0 ≤ l)
    (budget : Rlow ≤ reciprocalMass (lowSites L M D P)) (r : ℕ) :
    let a := tierRows P F rows site L M pins r
    (∀ p ∈ P, (a p).Nonempty) ∧
    (∑ e ∈ F, w e) - l * (reciprocalMass (Ioc L M) - 1 - Rlow) ≤
      ∑ p ∈ P, tierPeak P F rows site w φ L M l a p := by
  intro a
  have ha : ∀ p ∈ P, cofactorSet D p ∈ a p := tier_rows_actual band ok hm hl forces inc r
  refine ⟨fun p hp => ⟨_,ha p hp⟩,?_⟩
  have ub : (∑ p ∈ P, ownCost L M P p (cofactorSet D p)) ≤
      reciprocalMass (Ioc L M) - 1 - Rlow := by
    rw [own_mass_unit (fun p hp => (band _ hp).1.pos) ok hm hl]
    exact sub_le_sub_left budget _
  have v := sub_le_sub (tier_covered_weight (fun p h => (band _ h).1) inc nw)
    (mul_le_mul_of_nonneg_left ub lp)
  have e := net_price_zero (carry_actual_links band ok hm) φ
  apply v.trans
  rw [←add_zero ((∑ p ∈ P, ∑ e ∈ hits rows site F p (cofactorSet D p), w e) - _),
    ←e,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h : (a p).Nonempty := ⟨_,ha p hp⟩
  rw [tierPeak,dif_pos h]
  exact le_sup' (tierScore P F rows site w φ L M l p) (ha p hp)

end
end Erdos287.Scheme19Row
