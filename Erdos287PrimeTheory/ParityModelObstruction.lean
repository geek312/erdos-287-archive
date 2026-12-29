import Erdos287PrimeTheory.EbadiPareto

namespace Erdos287PrimeTheory.Fusion
open Finset Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

open Erdos287 Filter MeasureTheory Real

def parityFactor (m : ℕ) : ℝ :=
  if Odd m ∧ Squarefree m then ∏ p ∈ m.primeFactors, (p:ℝ)/((p:ℝ)-2) else 0

def rhoPlus (C : ℝ) (N m : ℕ) : ℝ :=
  ((1+(μ m:ℝ))/2) * (4*C*parityFactor m/log N)

theorem parityFactor_mul {a b : ℕ} (c : a.Coprime b) :
    parityFactor (a*b) = parityFactor a * parityFactor b := by
  by_cases h : Odd a ∧ Squarefree a ∧ Odd b ∧ Squarefree b
  · obtain ⟨oa,sa,ob,sb⟩ := h
    have de : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hp hq
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (c ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))
    simp only [parityFactor, if_pos (And.intro oa sa), if_pos (And.intro ob sb),
      if_pos (And.intro (oa.mul ob) (Nat.squarefree_mul_iff.mpr ⟨c,sa,sb⟩)),
      Nat.primeFactors_mul sa.ne_zero sb.ne_zero, prod_union de]
  · simp only [parityFactor,Nat.odd_mul,Nat.squarefree_mul_iff]
    split_ifs <;> first | tauto | simp

theorem rho_plus_mul_mobius (C : ℝ) (N m : ℕ) :
    rhoPlus C N m * (μ m:ℝ) = rhoPlus C N m := by
  by_cases h : Squarefree m
  · rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
        (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr h) with v|v <;>
      simp [rhoPlus,v]
  · simp [rhoPlus,parityFactor,h]

theorem rho_prime (C : ℝ) (N : ℕ) {p : ℕ} (h : p.Prime) : rhoPlus C N p = 0 := by
  simp [rhoPlus,ArithmeticFunction.moebius_apply_prime h]

theorem rho_triple (C : ℝ) (N : ℕ) {m : ℕ} (s : Squarefree m)
    (h : m.primeFactorsList.length = 3) : rhoPlus C N m = 0 := by
  norm_num [rhoPlus,ArithmeticFunction.moebius_apply_of_squarefree s,
    ArithmeticFunction.cardFactors_apply,h]

def mass (S : Finset ℕ) (C : ℝ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ S, rhoPlus C N m * f m

theorem parity_exact_saturation (S : Finset ℕ) (C : ℝ) (N : ℕ) (w : ℕ → ℝ) :
    mass S C N (fun m => ind m.Prime) = 0 ∧
    mass S C N (fun m => ind (triple N m)) = 0 ∧
    mass S C N (fun m => w m * (μ m:ℝ)) = mass S C N w := by
  refine ⟨sum_eq_zero fun m _ => ?_,sum_eq_zero fun m _ => ?_,sum_congr rfl fun m _ => ?_⟩
  · by_cases h : m.Prime
    · simp [rho_prime C N h]
    · simp [ind,h]
  · by_cases h : triple N m
    · have len := h.2.2
      simp [switched] at len
      rw [rho_triple C N h.2.1 len.1,zero_mul]
    · simp [ind,h]
  · dsimp
    rw [mul_comm (w m),← mul_assoc,rho_plus_mul_mobius]

def rhoTerm (S : ℕ → Finset ℕ) (c : ℝ) (C : ℕ → Cut) (L : ℕ → ℕ → ℝ)
    (f : Cut → ℕ → ℕ → ℤ) (N : ℕ) :=
  mass (S N) c N (applyRow (L N) (f (C N)))

def rhoGap (S : ℕ → Finset ℕ) (c : ℝ) (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) (N : ℕ) :=
  mass (S N) c N (sieve (L N)) - rhoTerm S c C L remPart N

theorem rho_gap_exact (S : ℕ → Finset ℕ) (c : ℝ) (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) (N : ℕ) :
    rhoGap S c C L N = rhoTerm S c C L typeI N + rhoTerm S c C L smallProduct N +
      rhoTerm S c C L longTail N + rhoTerm S c C L shells N := by
  rw [rhoGap,← (parity_exact_saturation (S N) c N (sieve (L N))).2.2,sub_eq_iff_eq_add]
  unfold rhoTerm mass
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [pareto_partition (C N)]
  ring

end
end Erdos287PrimeTheory.Fusion
