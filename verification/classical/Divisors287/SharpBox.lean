import Divisors287.Incidence
import Divisors287.RootBox
import Divisors287.FourRows
import Erdos287.WeightedBV.DivisorMean

namespace Erdos287.Denominator
open Finset WeightedBV
noncomputable section
set_option maxHeartbeats 1500000

theorem sum_sharp {X : ℝ} (hX : 1 ≤ X) (k : ℕ) :
    (∑ q ∈ box k X, sharp_mult q / (∏ i, q i:ℕ)) ≤ (1 + Real.log X)^(15*k) := by
  have hb := pow_le_pow_left₀ (sum_nonneg (s:=Ioc (0:ℕ) ⌊X⌋₊)
    (f:=fun n : ℕ => (orderedDivisor 15 n:ℝ) / n) (fun _ _ => by positivity)) (sum_orderedDivisor_div_le_real 15 hX) k
  rw [pow_mul]
  refine le_trans ?_ hb
  let U := Fintype.piFinset (fun _ : Fin k => Ioc 0 ⌊X⌋₊)
  calc
    _ = ∑ q ∈ box k X, ∏ i, (orderedDivisor 15 (q i):ℝ) / q i := by
      exact sum_congr rfl fun q _ => by rw [sharp_mult,Nat.cast_prod,prod_div_distrib]
    _ ≤ ∑ q ∈ U, ∏ i, (orderedDivisor 15 (q i):ℝ) / q i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity)
    _ = _ := by
      rw [← prod_univ_sum (fun _ : Fin k => Ioc 0 ⌊X⌋₊)
        (fun _ (n : ℕ) => (orderedDivisor 15 n:ℝ) / n)]
      simp

theorem short_weight_sharp {k : ℕ} (A : IntegerTemplate k) (lam : (Fin k → ℕ) →₀ ℝ)
    {X R : ℝ} (hX : 1 ≤ X) (hr : R^4 ≤ X) (hs : ∀ d ∈ lam.support, ((∏ i, d i:ℕ):ℝ) ≤ R)
    (sf : ∀ d ∈ lam.support, ∀ i, Squarefree (d i))
    (hl : ∀ d, |lam d| ≤ 1) {t : Finset ℕ} (ht : ∀ n ∈ t, (n:ℝ) ≤ X) :
    (∑ n ∈ t, (A.maynardWeight lam n)^2) ≤ 2 * X * (1 + Real.log X)^(15*k) := by
  calc
    _ ≤ ∑ n ∈ t, ∑ q ∈ box k X,
        if ∀ i, q i ∣ A.primeForm i n then sharp_mult q else 0 :=
      sum_le_sum fun n _ => (point_rows A lam n hl).trans (sharp_collected A lam hr hs sf n)
    _ ≤ 2 * X * ∑ q ∈ box k X, sharp_mult q / (∏ i, q i:ℕ) := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨a,b⟩ := mem_filter.mp hq
      have hp := fun i => (mem_Ioc.mp (Fintype.mem_piFinset.mp a i)).1
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (root_card A q hp ht b)
        (show 0 ≤ sharp_mult q from prod_nonneg fun _ _ => by positivity)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sharp hX k) (by positivity)

end
end Erdos287.Denominator
