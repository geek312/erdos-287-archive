import Erdos287GapTheory.Certificates.IntegralWitness
import Erdos287GapTheory.Certificates.SparseWitness

namespace Erdos287GapTheory.Maynard.Short
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Layers
open Lean Elab Command

/- Each row is certified from its predecessor. The elaborator proposes
the integers; the kernel checks every recurrence and both final tables. -/
run_cmd
  let mut row := layers 15 0
  for n in [:401] do
    let rowName := mkIdent (.mkSimple s!"values{n}")
    let proofName := mkIdent (.mkSimple s!"check{n}")
    let nums := row.toArray.map fun x => Syntax.mkNumLit (toString x)
    let idx := Syntax.mkNumLit (toString n)
    elabCommand (← `(def $rowName : List ℕ := [$nums,*]))
    if n = 0 then
      elabCommand (← `(theorem $proofName : layers 15 $idx = $rowName := by decide +kernel))
    else
      let prev := mkIdent (.mkSimple s!"check{n-1}")
      let k := Syntax.mkNumLit (toString (n-1))
      elabCommand (← `(theorem $proofName : layers 15 $idx = $rowName := by
        rw [show ($idx : ℕ) = $k+1 by decide, layers, ($prev : _)]
        decide +kernel))
    let prior := row
    row := (List.range 16).map fun b =>
      ∑ j ∈ Finset.range (b+1), b.choose j * (2*j).factorial * prior[b-j]?.getD 0
end Layers

private theorem fitI400 :
    fits 400 28 Layers.values400 (momentTable 400 28) = true := by decide +kernel
private theorem fitJ399 :
    fits 399 30 Layers.values399 (momentTable 399 30) = true := by decide +kernel

/-- Exact simplex power-moment functional of the ten-term polynomial,
with the normalization (400!). -/
theorem sparse_integral_I : analyticMass 400 witness = (normI : ℂ) := by
  rw [← integral_I]
  symm
  apply integral_from_table 400 14 witness (momentTable 400 28) _ rfl
  · intro a b h
    exact analytic_entry Layers.check400 fitI400 h (by omega)
  · have h : witness.all (fun t => decide (t.1+2*t.2.1≤14)) = true := by decide
    exact fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)

/-- All 400 marginal energies, with the same normalization as the mass. -/
theorem sparse_integral_J :
    (400:ℂ)^2 * analyticMass 399 (integrateNumerator 14 witness) / ((15:ℕ).factorial:ℂ)^2 =
      (normJ:ℂ) := by
  have h : (integrateNumerator 14 witness).all (fun t => decide (t.1+2*t.2.1≤15)) = true := by decide +kernel
  have eq := integral_from_table 399 15 (integrateNumerator 14 witness) (momentTable 399 30)
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)) rfl
    (fun a b hab => analytic_entry Layers.check399 fitJ399 hab (by omega))
  rw [← integral_J,normalizedPrimeEnergy,← eq]
  push_cast
  rfl
end Erdos287GapTheory.Maynard.Short
