import Erdos287PrimeTheory.ChenMobius287
import Erdos287PrimeTheory.EbadiVaughan

namespace Erdos287PrimeTheory.Fusion
open Finset ArithmeticFunction Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The sieve sign and the marked prime are included in the coefficient.
For the marked branch the full divisor is the product of the sieve divisor
and the marked prime. The coprimality test retains the marked prime. -/
structure Cut where
  U : ℕ
  W : ℝ
  S : ℝ
  shell : ℕ → ℕ → ℕ → Prop

def shortPart (U k : ℕ) : ℤ := 2*smallMu U k -
  ∑ a ∈ k.divisors with a ≤ U^2, (smallMu U * smallMu U) a

def block (C : Cut) (_D k : ℕ) (select : ℕ → ℕ → Prop) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal with C.U < x.1 ∧ C.U < x.2,
    if select x.1 x.2 then μ x.1 * beta C.U x.2 else 0

def smallP (C : Cut) (D r : ℕ) : Prop := ((D*r:ℕ):ℝ) ≤ C.W
def removeP (C : Cut) (D r s : ℕ) : Prop :=
  smallP C D r ∨ C.S < s ∨ C.shell D r s

def remPart (C : Cut) (D k : ℕ) := block C D k (fun r s => ¬removeP C D r s)

theorem exact_cut (C : Cut) (D k : ℕ) :
    μ k = shortPart C.U k + block C D k (fun r _ => smallP C D r) +
      block C D k (fun r s => ¬smallP C D r ∧ C.S < s) +
      block C D k (fun r s => ¬smallP C D r ∧ (s:ℝ) ≤ C.S ∧ C.shell D r s) +
      remPart C D k := by
  rw [vaughan_mu_exact C.U k]
  unfold shortPart remPart block
  simp only [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases a : smallP C D x.1
  · simp [removeP,a]
  by_cases b : C.S < x.2
  · simp [removeP,a,b,not_le.mpr b]
  by_cases h : C.shell D x.1 x.2 <;> simp [removeP,a,b,h,le_of_not_gt b]

def sieve (lam : ℕ → ℝ) (m : ℕ) := ∑ D ∈ m.divisors, lam D

def applyRow (lam : ℕ → ℝ) (f : ℕ → ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑ D ∈ m.divisors, if D.Coprime (m/D) then lam D * (μ D:ℝ) * f D (m/D) else 0

theorem row_mobius (lam : ℕ → ℝ) (m : ℕ) :
    sieve lam m * (μ m:ℝ) = applyRow lam (fun _ k => μ k) m := by
  rw [sieve,sum_mul,applyRow]
  apply sum_congr rfl
  intro D h
  have mul := Nat.mul_div_cancel' (Nat.mem_divisors.mp h).1
  split
  next hc =>
    have H : μ m = μ D * μ (m/D) := by
      simpa only [mul] using isMultiplicative_moebius.map_mul_of_coprime hc
    rw [H, Int.cast_mul,mul_assoc]
  next hc =>
    have hn : ¬Squarefree m := fun s => hc (Nat.squarefree_mul_iff.mp
      (show Squarefree (D*(m/D)) by rwa [mul])).1
    simp [moebius_eq_zero_of_not_squarefree hn]


theorem row_sum_add (lam : ℕ → ℝ) (m : ℕ) (f g : ℕ → ℕ → ℤ) :
    applyRow lam (fun D k => f D k + g D k) m = applyRow lam f m + applyRow lam g m := by
  unfold applyRow
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D _
  split <;> simp [mul_add]

def typeI (C : Cut) : ℕ → ℕ → ℤ := fun _ k => shortPart C.U k
def smallProduct (C : Cut) : ℕ → ℕ → ℤ := fun D k => block C D k (fun r _ => smallP C D r)
def longTail (C : Cut) : ℕ → ℕ → ℤ :=
  fun D k => block C D k (fun r s => ¬smallP C D r ∧ C.S < s)
def shells (C : Cut) : ℕ → ℕ → ℤ :=
  fun D k => block C D k (fun r s => ¬smallP C D r ∧ (s:ℝ) ≤ C.S ∧ C.shell D r s)

theorem pareto_partition (C : Cut) (lam : ℕ → ℝ) (m : ℕ) :
    sieve lam m * (μ m:ℝ) =
    applyRow lam (typeI C) m + applyRow lam (smallProduct C) m +
    applyRow lam (longTail C) m + applyRow lam (shells C) m + applyRow lam (remPart C) m := by
  rw [row_mobius, ← row_sum_add, ← row_sum_add, ← row_sum_add, ← row_sum_add]
  exact congrArg (fun g => applyRow lam g m) (funext fun D => funext fun k => exact_cut C D k)

end
end Erdos287PrimeTheory.Fusion
