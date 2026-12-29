import Erdos287PrimeTheory.SwitchedTransfer

/-! The principal term for a switched row omits the moduli sharing a factor
with the row product. This bounds their total cost for nonnegative row masses. -/
open Finset OAI.LargePrimeGaps
open scoped Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

theorem totient_multiples (p Q : ℕ) :
    (∑ j ∈ Icc 1 Q, if p ∣ j then 1/(j.totient:ℝ) else 0) ≤
      (1/(p.totient:ℝ))*(harmonic Q:ℝ)^2 := by
  let f (d : ℕ) : ℝ := if d=p then 1 else 0
  have main := reciprocal_totient_divisor_sum_le f (fun d => by dsimp [f]; split <;> norm_num) Q
  have inner (j : ℕ) (hj : j ∈ Icc 1 Q) :
      (∑ d ∈ j.divisors, f d) / (j.totient:ℝ) =
        if p ∣ j then 1/(j.totient:ℝ) else 0 := by
    have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
    simp [f,Nat.mem_divisors,hj0,ite_div]
  rw [sum_congr rfl inner] at main
  apply main.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [f,ite_div,zero_div]
  simp only [sum_ite_eq',Finset.mem_Icc]
  split_ifs <;> first | exact le_rfl | positivity

/-- Summing the omitted coprimality factors costs at most the reciprocal
totients of the two prime factors, times a squared harmonic factor. -/
theorem switched_coprimality_error (Q : ℕ) (A : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (hp : ∀ a ∈ A, a.1.Prime ∧ a.2.Prime) (hw : ∀ a ∈ A, 0 ≤ w a) :
    (∑ j ∈ Icc 1 Q, (∑ a ∈ A, if (a.1*a.2).Coprime j then 0 else w a)/(j.totient:ℝ)) ≤
      (∑ a ∈ A, w a*(1/(a.1.totient:ℝ)+1/(a.2.totient:ℝ)))*(harmonic Q:ℝ)^2 := by
  simp only [sum_div]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro a ha
  have P := hp a ha
  have W := hw a ha
  have step (j : ℕ) :
      (if (a.1*a.2).Coprime j then 0 else w a)/(j.totient:ℝ) ≤
      w a*((if a.1 ∣ j then 1/(j.totient:ℝ) else 0)+(if a.2 ∣ j then 1/(j.totient:ℝ) else 0)) := by
    simp only [Nat.coprime_mul_iff_left,P.1.coprime_iff_not_dvd,P.2.coprime_iff_not_dvd]
    by_cases h₁ : a.1 ∣ j <;> by_cases h₂ : a.2 ∣ j <;>
      simp [h₁,h₂,div_eq_mul_inv,mul_add] <;> exact mul_nonneg W (by positivity)
  calc
    _ ≤ _ := sum_le_sum (fun j _ => step j)
    _ = w a*((∑ j ∈ Icc 1 Q, if a.1 ∣ j then 1/(j.totient:ℝ) else 0)+
          (∑ j ∈ Icc 1 Q, if a.2 ∣ j then 1/(j.totient:ℝ) else 0)) := by
      rw [← sum_add_distrib,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (totient_multiples a.1 Q) (totient_multiples a.2 Q)) W
    _ = _ := by ring

/-- The progression model retaining the rows coprime to the modulus. -/
def coprimeRowModel (A : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ a ∈ A, if (a.1*a.2).Coprime j then w a else 0)/(j.totient:ℝ)

/-- Replace the coprime row mass by a common mass in a mean-value estimate. -/
theorem switched_discrepancy_split (Q : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q) (A : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (F : ℕ → ℝ) (hp : ∀ a ∈ A, a.1.Prime ∧ a.2.Prime) (hw : ∀ a ∈ A, 0 ≤ w a) :
    (∑ j ∈ S, |F j-(∑ a ∈ A, w a)/(j.totient:ℝ)|) ≤
      (∑ j ∈ S, |F j-coprimeRowModel A w j|) +
        (∑ a ∈ A, w a*(1/(a.1.totient:ℝ)+1/(a.2.totient:ℝ)))*(harmonic Q:ℝ)^2 := by
  have splitRow (j : ℕ) : ((∑ a ∈ A, w a)/(j.totient:ℝ)) = coprimeRowModel A w j +
      (∑ a ∈ A, if (a.1*a.2).Coprime j then 0 else w a)/(j.totient:ℝ) := by
    unfold coprimeRowModel
    rw [← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp
  have pos (j : ℕ) : 0 ≤ (∑ a ∈ A, if (a.1*a.2).Coprime j then 0 else w a)/(j.totient:ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg (fun a ha => by split_ifs <;> simp [hw a ha])
  have row (j : ℕ) : |F j-(∑ a ∈ A, w a)/(j.totient:ℝ)| ≤
      |F j-coprimeRowModel A w j| + (∑ a ∈ A, if (a.1*a.2).Coprime j then 0 else w a)/(j.totient:ℝ) := by
    rw [splitRow,← sub_sub]
    apply (abs_sub ..).trans_eq
    rw [abs_of_nonneg (pos j)]
  calc
    _ ≤ _ := sum_le_sum (fun j _ => row j)
    _ = _ := sum_add_distrib
    _ ≤ _ := by
      apply add_le_add le_rfl
      refine (sum_le_sum_of_subset_of_nonneg hS ?_).trans (switched_coprimality_error Q A w hp hw)
      intro j _ _
      exact pos j


end
end Erdos287PrimeTheory.Chen