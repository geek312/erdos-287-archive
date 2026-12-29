import Erdos287.Scheme9Factor
import Mathlib

/-!
# Multiplicative contraction of a well-factorable sequence

The extension to prime powers allows overlapping prime support in the
two convolution factors. No factorability of an unmodified upper sieve
weight is asserted here.
-/
namespace Erdos287.Scheme12WellFactorableCollapse

open Finset
noncomputable section

def retain (K p : ℕ) : ℝ :=
  if 2 ≤ K ∧ K < p then ((p:ℝ) - K + 1)/(p-1 : ℝ) else 1

theorem retain_bounds (K p : ℕ) : 0 < retain K p ∧ retain K p ≤ 1 := by
  unfold retain
  split
  · rename_i h
    have hk : (2:ℝ) ≤ K := by exact_mod_cast h.1
    have hp : (K:ℝ) < p := by exact_mod_cast h.2
    have ht : 0 < (p:ℝ)-1 := by linarith
    exact ⟨div_pos (by linarith) ht,(div_le_one ht).mpr (by linarith)⟩
  · exact ⟨zero_lt_one,le_rfl⟩

def multiplier (K n : ℕ) :=
  n.factorization.prod fun p j => retain K p ^ j

theorem multiplier_bounds (K n : ℕ) :
    0 < multiplier K n ∧ multiplier K n ≤ 1 := by
  unfold multiplier Finsupp.prod
  refine ⟨prod_pos fun p _ => pow_pos (retain_bounds K p).1 _,?_⟩
  exact prod_le_one (fun p _ => pow_nonneg (retain_bounds K p).1.le _)
    fun p _ => pow_le_one₀ (retain_bounds K p).1.le (retain_bounds K p).2

theorem multiplier_mul (K : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplier K (a*b) = multiplier K a * multiplier K b := by
  unfold multiplier
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem multiplier_squarefree (K : ℕ) {n : ℕ} (hn : Squarefree n) :
    multiplier K n = ∏ p ∈ n.primeFactors, retain K p := by
  unfold multiplier Finsupp.prod
  rw [Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hn pr dv]
  exact pow_one _

open Scheme9
variable {D : ℝ} {f : ArithmeticFunction ℝ}

def contracted (K : ℕ) (a : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => multiplier K n * a n,by simp⟩

theorem contracted_apply (K : ℕ) (a : ArithmeticFunction ℝ) (n : ℕ) :
    contracted K a n = multiplier K n * a n := rfl

theorem contracted_squarefree (K : ℕ) (a : ArithmeticFunction ℝ)
    {n : ℕ} (hn : Squarefree n) :
    contracted K a n = (∏ p ∈ n.primeFactors, retain K p) * a n := by
  rw [contracted_apply,multiplier_squarefree K hn]

theorem contracted_convolution (K : ℕ) (a b : ArithmeticFunction ℝ) :
    contracted K (a*b) = contracted K a * contracted K b := by
  ext n
  rw [contracted_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h0 : x.1 * x.2 ≠ 0 := h.symm ▸ hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h0
  rw [contracted_apply,contracted_apply,← h,multiplier_mul K ha hb]
  ring

theorem contracted_ne_zero (K : ℕ) (a : ArithmeticFunction ℝ) (n : ℕ) :
    contracted K a n ≠ 0 ↔ a n ≠ 0 := by
  rw [contracted_apply,mul_ne_zero_iff]
  exact and_iff_right (multiplier_bounds K n).1.ne'

theorem contracted_support (K : ℕ) (R : ℝ) (a : ArithmeticFunction ℝ) :
    Supported R (contracted K a) ↔ Supported R a := by
  simp only [Supported,contracted_ne_zero]

theorem contracted_norm (K : ℕ) (a : ArithmeticFunction ℝ) (n : ℕ) :
    ‖contracted K a n‖ ≤ ‖a n‖ := by
  obtain ⟨hp,hu⟩ := multiplier_bounds K n
  rw [contracted_apply,norm_mul,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

private theorem contract_split {R S : ℝ} {P : ArithmeticFunction ℝ → Prop} (K : ℕ)
    (stable : ∀ a, P a → P (contracted K a)) (h : Split R S f P) :
    Split R S (contracted K f) P := by
  obtain ⟨a,b,ha,hb,ba,bb,e⟩ := h
  refine ⟨_,_,(contracted_support K _ _).mpr ha,(contracted_support K _ _).mpr hb,
    stable _ ba,stable _ bb,?_⟩
  intro n hn
  rw [← contracted_convolution,contracted_apply,contracted_apply,e n hn]

theorem contracted_well_factorable (K : ℕ) (hf : WellFactorable D f) :
    WellFactorable D (contracted K f) := by
  intro R S hR hS e
  exact contract_split K (fun a h n => (contracted_norm K a n).trans (h n)) (hf R S hR hS e)

theorem contracted_admissible (K : ℕ) (hf : Admissible D f) :
    Admissible D (contracted K f) := by
  refine ⟨fun n hn h => hf.1 n hn ((contracted_ne_zero K f n).mp h),?_⟩
  intro R S hR hS e
  exact contract_split K (fun a h n => (contracted_norm K a n).trans (h n)) (hf.2 R S hR hS e)

end
end Erdos287.Scheme12WellFactorableCollapse

