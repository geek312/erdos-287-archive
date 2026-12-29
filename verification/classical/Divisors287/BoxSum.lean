import Divisors287.RootBox
import Divisors287.FourRows
import Erdos287.WeightedBV.DivisorMean

namespace Erdos287.Denominator
open Finset WeightedBV
noncomputable section
set_option maxHeartbeats 1500000

theorem fourth_reciprocal {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, (n.divisors.card:ℝ)^4 / n) ≤ (1 + Real.log X)^16 := by
  refine le_trans ?_ (sum_orderedDivisor_div_le_real (2^4) hX)
  refine sum_le_sum fun n hn => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast divisor_pow_le_ordered 4 (mem_Ioc.mp hn).1

theorem sum_box {X : ℝ} (hX : 1 ≤ X) (k : ℕ) :
    (∑ q ∈ box k X, multiplicity q / (∏ i, q i:ℕ)) ≤ (1 + Real.log X)^(16*k) := by
  have hb := pow_le_pow_left₀ (sum_nonneg (s:=Ioc (0:ℕ) ⌊X⌋₊)
    (f:=fun n : ℕ => (n.divisors.card:ℝ)^4 / n) (fun _ _ => by positivity)) (fourth_reciprocal hX) k
  rw [pow_mul]
  refine le_trans ?_ hb
  let U := Fintype.piFinset (fun _ : Fin k => Ioc 0 ⌊X⌋₊)
  calc
    _ = ∑ q ∈ box k X, ∏ i, ((q i).divisors.card:ℝ)^4 / q i := by
      exact sum_congr rfl fun q _ => by rw [multiplicity,Nat.cast_prod,prod_div_distrib]
    _ ≤ ∑ q ∈ U, ∏ i, ((q i).divisors.card:ℝ)^4 / q i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity)
    _ = _ := by
      rw [← prod_univ_sum (fun _ : Fin k => Ioc 0 ⌊X⌋₊)
        (fun _ (n : ℕ) => (n.divisors.card:ℝ)^4 / n)]
      simp

theorem short_weight_bound {k : ℕ} (A : IntegerTemplate k) (lam : (Fin k → ℕ) →₀ ℝ)
    {X R : ℝ} (hX : 1 ≤ X) (hr : R^4 ≤ X) (hs : ∀ d ∈ lam.support, ((∏ i, d i:ℕ):ℝ) ≤ R)
    (hl : ∀ d, |lam d| ≤ 1) {t : Finset ℕ} (ht : ∀ n ∈ t, (n:ℝ) ≤ X) :
    (∑ n ∈ t, (A.maynardWeight lam n)^2) ≤ 2 * X * (1 + Real.log X)^(16*k) := by
  calc
    _ ≤ ∑ n ∈ t, ∑ q ∈ box k X,
        if ∀ i, q i ∣ A.primeForm i n then multiplicity q else 0 :=
      sum_le_sum fun n _ => (point_rows A lam n hl).trans (collected A lam hr hs n)
    _ ≤ 2 * X * ∑ q ∈ box k X, multiplicity q / (∏ i, q i:ℕ) := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨a,b⟩ := mem_filter.mp hq
      have hp := fun i => (mem_Ioc.mp (Fintype.mem_piFinset.mp a i)).1
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (root_card A q hp ht b)
        (show 0 ≤ multiplicity q from prod_nonneg fun _ _ => by positivity)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_box hX k) (by positivity)

end
end Erdos287.Denominator
