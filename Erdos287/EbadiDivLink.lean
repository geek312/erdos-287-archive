import Erdos287PrimeTheory.EbadiCore
import Erdos287.EbadiDivExtract

/-! Link the radical obstruction to each selected term of the Pareto partition. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


open Erdos287PrimeTheory.Fusion
open scoped Classical

theorem beta_fusion (U s : ℕ) : beta U s = Erdos287PrimeTheory.Fusion.beta U s := by
  rw [beta,beta_formula]
  simp only [Nat.cast_le]

theorem K_fusion (C : Cut) (D n : ℕ) :
    K C.U C.S n = block C D n (fun _ s => (s:ℝ) ≤ C.S) := by
  rw [K,block,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [term,beta_fusion]
  simp only [Nat.cast_lt]
  split_ifs <;> first | rfl | tauto

/-- The selector can depend on the full divisor D and both factors.
Consequently this holds separately for all four Type II regions. -/
theorem selected_block_vanishing {a b D : ℕ} (C : Cut) (na : a ≠ 0) (le : rad a ≤ C.U)
    (rough : Rough C.U b) (bad : ¬ Squarefree a)
    (h : D ∈ (a*b).divisors) (co : D.Coprime (a*b/D)) (md : μ D ≠ 0)
    (select : ℕ → ℕ → Prop) : block C D (a*b/D) select = 0 := by
  unfold block
  apply sum_eq_zero
  rintro ⟨r,s⟩ rs
  obtain ⟨div,_⟩ := mem_filter.mp rs
  have v := factor_vanishing na (Nat.cast_le.mpr le) rough bad h co md div
  rw [beta_fusion] at v
  split
  · exact v
  · rfl

theorem selected_row_vanishing {a b : ℕ} (C : Cut) (na : a ≠ 0) (le : rad a ≤ C.U)
    (rough : Rough C.U b) (bad : ¬ Squarefree a) (w : ℕ → ℝ)
    (select : ℕ → ℕ → ℕ → Prop) :
    applyRow w (fun D k => block C D k (select D)) (a*b) = 0 := by
  unfold applyRow
  apply sum_eq_zero
  intro D h
  split
  next co =>
    by_cases md : μ D = 0
    · simp [md]
    dsimp only
    rw [selected_block_vanishing C na le rough bad h co md]
    simp
  · rfl

theorem pareto_radical_vanishing {a b : ℕ} (C : Cut) (na : a ≠ 0) (le : rad a ≤ C.U)
    (rough : Rough C.U b) (bad : ¬ Squarefree a) (w : ℕ → ℝ) :
    applyRow w (remPart C) (a*b) = 0 :=
  selected_row_vanishing C na le rough bad w (fun D r s => ¬ removeP C D r s)

end
end Erdos287.EbadiDiv
