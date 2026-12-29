import Bridge287.Common
import Erdos287.ClassicalDI.Main

/-! Apply the independent tail theorem to the recompiled finite
certificate. Both proofs are in the same Lean 4.35 environment here. -/
namespace Erdos287.FiniteCriterion
open Erdos287GapTheory

/-- Expand the threshold using the proved value of the block size.
This identity is symbolic. The integer itself is never evaluated. -/
theorem certified_M0 :
    ClassicalDI.M0 = 2 ^ (2 ^ (4096 * (145 * 2 ^ 400000000000)^10)) :=
  congrArg (fun b : ℕ => 2 ^ (2 ^ (4096 * (145 * b)^10))) ClassicalDI.blockSize_eq

theorem certified_interval {k M : ℕ} (u : Exceptional k M) :
    971 * 10^1997 < k ∧ 2247099760 * 10^1991 < M ∧ M < ClassicalDI.M0 ∧ k ≤ M :=
  bounds (N := ClassicalDI.M0) Erdos287.erdos_287_large u

theorem certified_finite :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite ∧
    {n : ℕ | ∃ S : Finset ℕ, IsExceptionalSet S ∧ n ∈ S}.Finite :=
  finiteness (N := ClassicalDI.M0) Erdos287.erdos_287_large

theorem certified_membership (A : Finset ℕ) :
    A ∈ survivors ClassicalDI.M0 ↔ IsExceptionalSet A :=
  present (N := ClassicalDI.M0) Erdos287.erdos_287_large

theorem certified_iff :
    OriginalStatement ↔ survivors ClassicalDI.M0 = ∅ :=
  criterion (N := ClassicalDI.M0) Erdos287.erdos_287_large

end Erdos287.FiniteCriterion
