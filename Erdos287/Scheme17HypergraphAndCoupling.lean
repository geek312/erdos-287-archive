import Erdos287.Scheme17HyperFractional
import Erdos287.Scheme17HyperImplication
import Erdos287.Scheme17HyperShared

namespace Erdos287.Scheme17Hyper
open Finset Scheme14Cycles Scheme15Pin Scheme16Component
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000


/-- The row packing bound can be tested on any component after any
number of rounds of implication pruning. -/
theorem coupled_component_bound {E P S : Type*}
    [DecidableEq E] [DecidableEq P] [DecidableEq S]
    {rows : E → Finset P} {site : E → P → S}
    {a : P → Finset (Finset S)} (ok : Realizable rows site a)
    (n : ℕ) (D : Finset E) (H : P → Finset (Finset E)) (y : P → Finset E → ℚ)
    (valid : ∀ p ∈ D.biUnion rows, Valid (vertices rows D p) (H p))
    (inc : ∀ p ∈ D.biUnion rows,
      Incompatible rows site ((reduce rows site)^[n] a) D p (H p))
    (pack : ∀ p ∈ D.biUnion rows, Packing (vertices rows D p) (H p) (y p)) :
    (D.card:ℚ) ≤ ∑ p ∈ D.biUnion rows,
      (((vertices rows D p).card:ℚ) - ∑ B ∈ H p, y p B) := by
  have b := capacity_bound ((repeated_pruning n).mpr ok) D
  have u : (D.card:ℚ) ≤ ∑ p ∈ D.biUnion rows,
      (capacity rows site ((reduce rows site)^[n] a) D p:ℚ) := by exact_mod_cast b
  exact u.trans (sum_le_sum fun p hp =>
    le_sub_iff_add_le.mpr (fractional_capacity (valid p hp) (inc p hp) (pack p hp)))

end
end Erdos287.Scheme17Hyper

