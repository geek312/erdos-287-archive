import Erdos287.Scheme7ElevenGroupBounds
import Erdos287.Scheme7Decision
import Erdos287.Scheme7GapChain
import Erdos287.Scheme7PrimeGaps
import Erdos287.Scheme7Variance

/-! The zero-location assertion, twist bounds, RH gap input and quantitative
moment hypothesis are distinct. The gap and decision reductions are independent. -/
namespace Erdos287.Scheme7

theorem mesh_le_unitSteps_of_RH {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 2*10^200 < A.max' hA.nonempty) (gap : RHPrimeGapBound) :
    rhMesh (A.max' hA.nonempty) ≤ Scheme2.unitSteps A :=
  unitSteps_ge_gap_chain hA hM (rhMesh_bounds hM).2.2 gap

theorem unit_steps_ge_10_pow_97_of_RH_of_large {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 2*10^200 < A.max' hA.nonempty) (gap : RHPrimeGapBound) :
    10^97 < Scheme2.unitSteps A :=
  (rhMesh_bounds hM).1.trans_le (mesh_le_unitSteps_of_RH hA hM gap)

end Erdos287.Scheme7
