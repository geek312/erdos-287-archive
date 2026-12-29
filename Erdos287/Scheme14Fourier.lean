import Erdos287.Scheme14FourierWeights
import Erdos287.Scheme14FourierOrthogonality

/-! Exact inversion for the distribution of a finite reciprocal sum.
No analytic estimate of the nonzero frequencies is used here. -/
namespace Erdos287.Scheme14Fourier
open Finset
noncomputable section

variable {U : Finset ℕ} {D : ℕ} {ξ : ℚ}

theorem scaled_sum (hU : ∀ n ∈ U, 0 < n) (hd : ∀ n ∈ U, n ∣ D) :
    (D:ℚ)*(∑ n ∈ U, (1:ℚ)/n) = ((∑ n ∈ U, D/n : ℕ):ℚ) := by
  rw [Finset.mul_sum,Nat.cast_sum]
  refine sum_congr rfl ?_
  intro n hn
  rw [← mul_div_assoc,mul_one,div_eq_iff (Nat.cast_ne_zero.mpr (hU n hn).ne'),mul_comm]
  exact_mod_cast (Nat.mul_div_cancel' (hd n hn)).symm

theorem subset_integral (hU : ∀ n ∈ U, 0 < n) (hd : ∀ n ∈ U, n ∣ D)
    (integral : ∃ k : ℤ, (D:ℚ)*ξ = k) {T : Finset ℕ} (sub : T ⊆ U) :
    ∃ k : ℤ, (D:ℚ)*((∑ n ∈ T, (1:ℚ)/n)-ξ) = k := by
  obtain ⟨k,hk⟩ := integral
  refine ⟨((∑ n ∈ T, D/n : ℕ):ℤ) - k,?_⟩
  rw [mul_sub,scaled_sum (fun n hn => hU n (sub hn)) (fun n hn => hd n (sub hn)),hk]
  push_cast
  rfl

variable [NeZero D]

theorem inversion (ρ : ℝ) (hU : ∀ n ∈ U, 0 < n) (hd : ∀ n ∈ U, n ∣ D)
    (hsmall : ∑ n ∈ U, (1:ℚ)/n < 1) (lo : 0 ≤ ξ) (hi : ξ < 1)
    (integral : ∃ k : ℤ, (D:ℚ)*ξ = k) :
    (D:ℂ)*(prob U ρ ξ : ℂ) = ∑ h : ZMod D, coeff U ρ ξ h := by
  simp_rw [coeff_sum]
  rw [Finset.sum_comm,prob,Complex.ofReal_sum,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro T hT
  have sub := mem_powerset.mp hT
  have nn : 0 ≤ ∑ n ∈ T, (1:ℚ)/n := sum_nonneg (fun _ _ => by positivity)
  have sm : ∑ n ∈ T, (1:ℚ)/n < 1 := lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) hsmall
  rw [← Finset.mul_sum,orthogonality D nn sm lo hi (subset_integral hU hd integral sub)]
  split <;> simp [mul_comm]

end
end Erdos287.Scheme14Fourier
