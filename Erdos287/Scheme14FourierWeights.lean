import Erdos287.Scheme14FourierDefs

/-! Expand the independent Bernoulli product by its selected subset.
The characteristic function identity is polynomial in the parameter. -/
namespace Erdos287.Scheme14Fourier
open Finset
noncomputable section

def weight (U T : Finset ℕ) (ρ : ℝ) : ℝ :=
  ρ^T.card * (1-ρ)^(U \ T).card

def prob (U : Finset ℕ) (ρ : ℝ) (ξ : ℚ) : ℝ :=
  ∑ T ∈ U.powerset, if (∑ n ∈ T, (1:ℚ)/n) = ξ then weight U T ρ else 0

theorem total (U : Finset ℕ) (ρ : ℝ) : ∑ T ∈ U.powerset, weight U T ρ = 1 := by
  simpa [weight] using
    (prod_add (fun _ : ℕ => ρ) (fun _ => 1-ρ) U).symm

theorem weight_nonneg (U T : Finset ℕ) {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    0 ≤ weight U T ρ :=
  mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _)

theorem prob_nonneg (U : Finset ℕ) (ξ : ℚ) {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    0 ≤ prob U ρ ξ := by
  apply sum_nonneg
  intro T _
  split
  · exact weight_nonneg _ _ lo hi
  · exact le_rfl

theorem prob_le_one (U : Finset ℕ) (ξ : ℚ) {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    prob U ρ ξ ≤ 1 := by
  refine le_trans ?_ (total U ρ).le
  apply sum_le_sum
  intro T _
  split
  · exact le_rfl
  · exact weight_nonneg _ _ lo hi

theorem subset_of_pos {U : Finset ℕ} {ξ : ℚ} {ρ : ℝ} (hp : 0 < prob U ρ ξ) :
    ∃ T ⊆ U, ∑ n ∈ T, (1:ℚ)/n = ξ := by
  by_contra! h
  apply hp.ne'
  refine sum_eq_zero ?_
  intro T t
  exact if_neg (h T (mem_powerset.mp t))

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_sum (T : Finset ℕ) (f : ℕ → ℝ) :
    phase (∑ n ∈ T, f n) = ∏ n ∈ T, phase (f n) := by
  induction T using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert a T e ih => rw [sum_insert e,prod_insert e,phase_add,ih]

theorem product_sum (U : Finset ℕ) (ρ x : ℝ) :
    (∏ n ∈ U, factor ρ (x/n)) =
      ∑ T ∈ U.powerset, (weight U T ρ : ℂ) * phase (x*((∑ n ∈ T, (1:ℚ)/n:ℚ):ℝ)) := by
  have id (n : ℕ) : factor ρ (x/n) = ρ * phase (x/n) + (1-(ρ:ℂ)) :=
    add_comm _ _
  simp_rw [id]
  rw [prod_add]
  refine sum_congr rfl ?_
  intro T _
  unfold weight
  rw [prod_mul_distrib,prod_const,prod_const]
  push_cast
  rw [Finset.mul_sum,phase_sum]
  simp only [← mul_div_assoc,mul_one]
  ring

theorem coeff_sum {D : ℕ} (U : Finset ℕ) (ρ : ℝ) (ξ : ℚ) (h : ZMod D) :
    coeff U ρ ξ h = ∑ T ∈ U.powerset, (weight U T ρ : ℂ) *
      phase ((hrep h:ℝ)*(((∑ n ∈ T, (1:ℚ)/n:ℚ)-ξ:ℚ):ℝ)) := by
  rw [coeff,product_sum,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro T _
  rw [mul_assoc,← phase_add,Rat.cast_sub,neg_mul,← sub_eq_add_neg,← mul_sub]

end
end Erdos287.Scheme14Fourier
