import Erdos287.Scheme18HyperJoint
import Erdos287.Scheme18CarryExamples

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

open Scheme14 Scheme17Hyper
variable {A : Finset ℕ} {p M : ℕ}

/-- The projections at p and p² are stored as full cofactor rows.
Remove all multiples of p inside U before applying the shifted residue test. -/
def CarryCompatible (p : ℕ) (U V : Finset ℕ) : Prop :=
  (∀ j, j ∈ V ↔ j*p ∈ U) ∧
  (∑ k ∈ V, (k:ZMod p)⁻¹) = 0 ∧ Regular p (mass V / p) ∧
  (∑ j ∈ off U p, (j:ZMod p)⁻¹) = -residue p (mass V / p)

def carryExtension (a : ℕ → Finset (Finset ℕ)) (p : ℕ) (U : Finset ℕ) : Prop :=
  ∃ V ∈ a (p^2), CarryCompatible p U V

def carryPrune (a : ℕ → Finset (Finset ℕ)) (p : ℕ) :=
  (a p).filter (carryExtension a p)

theorem carry_pruning (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p^3) (one : mass A = 1)
    {a : ℕ → Finset (Finset ℕ)}
    (u : cofactorSet A p ∈ a p) (v : secondLayer A p ∈ a (p^2)) :
    cofactorSet A p ∈ carryPrune a p := by
  unfold carryPrune
  rw [mem_filter]
  refine ⟨u,_,v,?_,two_layer_carry hp inside small one⟩
  intro j
  rw [secondLayer_eq hp.pos,mem_cofactorSet hp.pos]

/-- Every finite number of hyper-clause rounds retains the actual rows,
so the two-layer projection can also be tested after resolution. -/
theorem carry_after_resolution {E : Type*} {rows : E → Finset ℕ}
    {site : E → ℕ → ℕ} {a : ℕ → Finset (Finset ℕ)}
    (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p^3) (one : mass A = 1)
    (ok : ∀ q, cofactorSet A q ∈ a q)
    (edges : ∀ e, ∃ q ∈ rows e, site e q ∈ cofactorSet A q) (n : ℕ) :
    cofactorSet A p ∈ carryPrune ((hyperReduce rows site)^[n] a) p := by
  have retained (k : ℕ) : ∀ q, cofactorSet A q ∈ ((hyperReduce rows site)^[k] a) q := by
    induction k with
    | zero => exact ok
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fun q => mem_filter.mpr ⟨ih q,fun _ h => must_sound ih edges h⟩
  exact carry_pruning hp inside small one (retained n p) (retained n (p^2))

end
end Erdos287.Scheme18Global

