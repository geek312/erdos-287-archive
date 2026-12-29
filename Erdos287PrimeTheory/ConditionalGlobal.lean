import Erdos287_Prime_Certificate
import Erdos287PrimeTheory.DivisorSplit

/-! Exact arithmetic meaning of the polynomial-tail inequality and the finite certificate bridge. -/

open scoped BigOperators Classical
open Erdos287Certificate
open OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1

namespace Erdos287PrimeTheory

noncomputable section

def exceptions : Finset ℕ := {1, 6, 14, 15, 16, 17, 18, 74, 75, 76, 77, 78}

def squarefreeBand (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).filter
    (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1))

def divisorSlice (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ q ∈ squarefreeBand N, Real.log q * ∑ d ∈ (2*q-1).divisors.filter P,
    (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

def windowMass (N : ℕ) : ℝ :=
  ∑ q ∈ squarefreeBand N, Real.log q * ArithmeticFunction.vonMangoldt (2*q-1)

theorem slice_partition (N : ℕ) (y : ℝ) :
    divisorSlice N (fun d => (d : ℝ) ≤ y) + divisorSlice N (fun d => y < (d : ℝ)) =
    windowMass N := by
  unfold divisorSlice windowMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_add, divisor_split]

theorem windowMass_pos_iff (N : ℕ) : 0 < windowMass N ↔ Window N := by
  constructor
  · intro h
    by_contra hnone
    apply ne_of_gt h
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨hq0, hc, hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqI, hp⟩ := Finset.mem_filter.mp hq0
    have hqN : q ≤ N := (Finset.mem_Icc.mp hqI).2
    change N ≤ 2*q-1 at hc
    have hqp : Nat.Prime q := hp
    have h2 := hqp.two_le
    have hcomp : ¬ (2*q-1).Prime := fun hprime =>
      hnone (covered (q := q) ⟨hqp,hprime⟩ hqN (by omega))
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun hpow => hcomp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hpow⟩)), mul_zero]
  · intro h
    obtain ⟨q, ⟨hq,hp⟩, hqN, hNq⟩ := (window_iff N).mp h
    have hq2 := hq.two_le
    have hmem : q ∈ squarefreeBand N := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hqN⟩,hq⟩, by omega, hp.squarefree⟩
    have hpos : 0 < Real.log q * ArithmeticFunction.vonMangoldt (2*q-1) := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact mul_pos (Real.log_pos (by exact_mod_cast hq.one_lt))
        (Real.log_pos (by exact_mod_cast hp.one_lt))
    apply lt_of_lt_of_le hpos
    apply Finset.single_le_sum _ hmem
    intro r hr
    have hrp := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hrp.one_le))
      ArithmeticFunction.vonMangoldt_nonneg

theorem tail_inequality_iff (N : ℕ) (y : ℝ) :
    (-divisorSlice N (fun d => (d : ℝ) ≤ y) < divisorSlice N (fun d => y < (d : ℝ))) ↔
      Window N := by
  rw [← windowMass_pos_iff, ← slice_partition N y]
  constructor <;> intro h <;> linarith

/-- The lower endpoint is open. All divisors up to the power cutoff enter the right-hand scale. -/
def ExplicitLargeDivisorBound_Above_1e200 : Prop :=
  ∀ N : ℕ, 10^200 < N →
    -divisorSlice N (fun d => (d : ℝ) ≤ (N : ℝ)^(9/20 : ℝ)) <
      divisorSlice N (fun d => (N : ℝ)^(9/20 : ℝ) < (d : ℝ))

/-- Separate, numerically testable uniform estimates suffice when their constants leave a margin. -/
theorem tail_of_separate_estimates {a b : ℝ} (hgap : b < a)
    (hsmall : ∀ N : ℕ, 10^200 < N →
      a*N ≤ divisorSlice N (fun d => (d : ℝ) ≤ (N : ℝ)^(9/20 : ℝ)))
    (hlarge : ∀ N : ℕ, 10^200 < N →
      -(b*N) ≤ divisorSlice N (fun d => (N : ℝ)^(9/20 : ℝ) < (d : ℝ))) :
    ExplicitLargeDivisorBound_Above_1e200 := by
  intro N hN
  have hn : 0 < N := by omega
  have h := mul_lt_mul_of_pos_right hgap (show (0:ℝ) < N by exact_mod_cast hn)
  linarith [hsmall N hN, hlarge N hN]

private theorem good_residue {q : ℕ} (h : Good q) (h3 : 3 < q) : q % 6 = 1 := by
  have h2 : ¬ 2 ∣ q := fun hq => by
    rcases (Nat.dvd_prime h.1).mp hq with hh | hh <;> omega
  have ht : ¬ 3 ∣ q := fun hq => by
    rcases (Nat.dvd_prime h.1).mp hq with hh | hh <;> omega
  have hc : ¬ 3 ∣ 2*q-1 := fun hh => by
    rcases (Nat.dvd_prime h.2).mp hh with hh | hh <;> omega
  have hcases : q%6 = 0 ∨ q%6 = 1 ∨ q%6 = 2 ∨ q%6 = 3 ∨ q%6 = 4 ∨ q%6 = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr
  · exact (h2 ⟨3*(q/6), by omega⟩).elim
  · exact hr
  · exact (h2 ⟨3*(q/6)+1, by omega⟩).elim
  · exact (ht ⟨2*(q/6)+1, by omega⟩).elim
  · exact (h2 ⟨3*(q/6)+2, by omega⟩).elim
  · exact (hc ⟨4*(q/6)+3, by omega⟩).elim

private theorem window_not_exception (N : ℕ) (h : Window N) : N ∉ exceptions := by
  obtain ⟨q,hg,hlo,hhi⟩ := (window_iff N).mp h
  have hq2 := hg.1.two_le
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton]
  intro he
  by_cases hq3 : q ≤ 3
  · omega
  have hr := good_residue hg (by omega)
  have hposs : q = 13 ∨ q = 43 ∨ q = 49 ∨ q = 55 ∨ q = 61 ∨ q = 67 ∨ q = 73 := by omega
  rcases hposs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (by unfold Good; decide : ¬ Good _) hg

private theorem short_window (N : ℕ) (hN : 1 ≤ N) (hsmall : N < 79)
    (goodN : N ∉ exceptions) : Window N := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at goodN
  have hr : (2 ≤ N ∧ N < 4) ∨ (3 ≤ N ∧ N < 6) ∨ (7 ≤ N ∧ N < 14) ∨
      (19 ≤ N ∧ N < 38) ∨ (31 ≤ N ∧ N < 62) ∨ (37 ≤ N ∧ N < 74) := by omega
  rcases hr with h | h | h | h | h | h
  · exact covered (q := 2) (by unfold Good; decide) h.1 h.2
  · exact covered (q := 3) (by unfold Good; decide) h.1 h.2
  · exact covered (q := 7) (by unfold Good; decide) h.1 h.2
  · exact covered (q := 19) (by unfold Good; decide) h.1 h.2
  · exact covered (q := 31) (by unfold Good; decide) h.1 h.2
  · exact covered (q := 37) (by unfold Good; decide) h.1 h.2

theorem finite_classification (N : ℕ) (hN : 1 ≤ N) (htop : N ≤ 10^200) :
    Window N ↔ N ∉ exceptions := by
  refine ⟨window_not_exception N, fun hn => ?_⟩
  by_cases h79 : 79 ≤ N
  · exact finite_coverage N h79 htop
  · exact short_window N hN (by omega) hn

theorem global_classification_under_explicit_tail
    (h_tail : ExplicitLargeDivisorBound_Above_1e200) (N : ℕ) (hN : 1 ≤ N) :
    (∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2*N ∧ Nat.Prime ((p+1)/2)) ↔
      N ∉ ({1, 6, 14, 15, 16, 17, 18, 74, 75, 76, 77, 78} : Finset ℕ) := by
  change Window N ↔ N ∉ exceptions
  by_cases htop : N ≤ 10^200
  · exact finite_classification N hN htop
  · exact ⟨window_not_exception N, fun _ =>
      (tail_inequality_iff N _).mp (h_tail N (by omega))⟩

end
end Erdos287PrimeTheory
