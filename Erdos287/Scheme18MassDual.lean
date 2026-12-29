import Erdos287.Scheme18MassPartition

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {E : Type*} {A Q : Finset ℕ} {L M : ℕ}
    {rows : E → Finset ℕ} {site : E → ℕ → ℕ} {w : E → ℝ} {D : Finset E}
    {a : ℕ → Finset (Finset ℕ)} {pins : ℕ → Finset ℕ}

/-- The empty family is separately infeasible. The chosen value in this case
never enters an estimate for a realized family. -/
def maxScore (rows : E → Finset ℕ) (site : E → ℕ → ℕ)
    (w : E → ℝ) (D : Finset E) (L M : ℕ) (l : ℝ) (a : ℕ → Finset (Finset ℕ)) (q : ℕ) :=
  if h : (a q).Nonempty then
    (a q).sup' h (fun U => (∑ e ∈ hits rows site D q U, w e) - l * cost L M q U)
  else 0

def Covers (A Q : Finset ℕ) (rows : E → Finset ℕ) (site : E → ℕ → ℕ)
    (D : Finset E) : Prop :=
  ∀ e ∈ D, ∃ q ∈ Q, q ∈ rows e ∧ site e q * q ∈ A

theorem weighted_obligations (high : HighPrimes Q M) (inc : Covers A Q rows site D)
    (nw : ∀ e ∈ D, 0 ≤ w e) :
    (∑ e ∈ D, w e) ≤ ∑ q ∈ Q, ∑ e ∈ hits rows site D q (cofactorSet A q), w e := by
  simp only [hits,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  obtain ⟨q,hq,r,h⟩ := inc e he
  have present := (mem_cofactorSet (high q hq).1.pos).mpr h
  apply le_trans _ (single_le_sum (fun p _ => ?_) hq)
  · rw [if_pos (And.intro r present)]
  · split
    · exact nw e he
    · exact le_rfl

/-- Lagrangian obstruction with any certified lower bound on omissions outside Q. -/
theorem mass_capacity_dual (high : HighPrimes Q M) (ok : IsExceptionalSet A)
    (hm : A.max' ok.nonempty = M) (hl : L < A.min' ok.nonempty)
    (admissible : ∀ q ∈ Q, cofactorSet A q ∈ a q)
    (inc : Covers A Q rows site D) (nw : ∀ e ∈ D, 0 ≤ w e)
    {l Rlow : ℝ} (lp : 0 ≤ l) (budget : Rlow ≤ reciprocalMass (lowSites L M A Q)) :
    (∑ e ∈ D, w e) - l * (reciprocalMass (Ioc L M) - 1 - Rlow) ≤
      ∑ q ∈ Q, maxScore rows site w D L M l a q := by
  have ub : (∑ q ∈ Q, cost L M q (cofactorSet A q)) ≤
      reciprocalMass (Ioc L M) - 1 - Rlow := by
    rw [mass_split_exceptional high ok hm hl]
    exact sub_le_sub_left budget _
  apply (sub_le_sub (weighted_obligations high inc nw) (mul_le_mul_of_nonneg_left ub lp)).trans
  rw [mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  have ha := admissible q hq
  rw [maxScore,dif_pos (show (a q).Nonempty from ⟨_,ha⟩)]
  exact le_sup' (fun U => (∑ e ∈ hits rows site D q U, w e) - l * cost L M q U) ha

/-- Adjacency and pre-existing entropy pins give the coverage and selection
hypotheses without assuming any row-capacity bound. -/
theorem arithmetic_mass_dual (high : HighPrimes Q M) (ok : IsExceptionalSet A)
    (hm : A.max' ok.nonempty = M) (hl : L < A.min' ok.nonempty)
    {t : ℕ} (ht : 0 < t) (small : t^2 < M)
    (forced : ∀ p ∈ Q, ∀ j ∈ pins p, EntropyPin M t p j)
    (edges : ArithmeticEdges M id rows site) (scope : D.biUnion rows ⊆ Q)
    (nw : ∀ e ∈ D, 0 ≤ w e)
    {l Rlow : ℝ} (lp : 0 ≤ l) (budget : Rlow ≤ reciprocalMass (lowSites L M A Q)) :
    (∑ e ∈ D, w e) - l * (reciprocalMass (Ioc L M) - 1 - Rlow) ≤
      ∑ q ∈ Q, maxScore rows site w D L M l (prune (arithOptions L M) pins) q := by
  refine mass_capacity_dual high ok hm hl ?_ ?_ nw lp budget
  · intro p hp
    have prime := (high p hp).1
    exact mem_filter.mpr ⟨arith_selected ok hm hl prime,
      fun {j} hj => entropy_pin ok hm ht small prime.pos (forced p hp j hj)⟩
  intro e he
  obtain ⟨p,hp,q,hq,m,hi,link⟩ := edges e
  have hit := high_hit ok hm hi
  have both : site e p * p ∈ A ∨ site e q * q ∈ A := by
    change Scheme9Paths.Connects m (site e p * p) (site e q * q) at link
    rcases link with ⟨x,y⟩|⟨y,x⟩
    · rwa [x,y]
    · rw [x,y];exact hit.symm
  rcases both with x|y
  · exact ⟨p,scope (mem_biUnion.mpr ⟨e,he,hp⟩),hp,x⟩
  · exact ⟨q,scope (mem_biUnion.mpr ⟨e,he,hq⟩),hq,y⟩

theorem capacity_endpoint (rows : E → Finset ℕ) (site : E → ℕ → ℕ)
    (D : Finset E) (a : ℕ → Finset (Finset ℕ)) (L M q : ℕ) :
    maxScore rows site (fun _ => 1) D L M 0 a q = (capacity rows site a D q:ℝ) := by
  unfold maxScore capacity
  split
  next h =>
    simp only [sum_const,nsmul_eq_mul,mul_one,zero_mul,sub_zero]
    apply le_antisymm
    · apply sup'_le
      exact fun b u => Nat.cast_le.mpr (Finset.le_sup
        (f:= fun U => (hits rows site D q U).card) u)
    obtain ⟨b,hb,eq⟩ := exists_mem_eq_sup' h (fun U => (hits rows site D q U).card)
    rw [←sup'_eq_sup h,eq]
    exact le_sup' (fun U => ((hits rows site D q U).card:ℝ)) hb
  next h => simp [not_nonempty_iff_eq_empty.mp h]

end
end Erdos287.Scheme18Global

