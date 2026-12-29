import Erdos287.WeightedBV.DivisorMean
import Erdos287.SieveWeights.Weights

/-! An elementary second-moment bound for the weight itself. The exponent
depends only on the number of forms. It is not optimized. -/
namespace Erdos287.Denominator
open Finset WeightedBV
noncomputable section
set_option maxHeartbeats 1200000
variable {k : ℕ} (A : IntegerTemplate k) (lam : (Fin k → ℕ) →₀ ℝ)

theorem form_inj (i : Fin k) : Function.Injective (A.primeForm i) := by
  intro m n h
  exact Nat.eq_of_mul_eq_mul_left (A.primeSlopes_pos i) (Nat.add_right_cancel h)

theorem w2_point (hk : 0 < k) (h : ∀ d, |lam d| ≤ 1) (n : ℕ) :
    A.maynardWeight lam n ^ 2 ≤ ∑ i, (((A.primeForm i n).divisors.card:ℝ) ^ (4*k)) := by
  classical
  let f : Fin k → Finset ℕ := fun i => (A.primeForm i n).divisors
  obtain ⟨j,hj,hmax⟩ := exists_max_image univ (fun i => (f i).card)
    ⟨⟨0,hk⟩,mem_univ _⟩
  have b : |∑ d ∈ Fintype.piFinset f, lam d| ≤ ((f j).card:ℝ)^k := by
    calc
      _ ≤ ∑ d ∈ Fintype.piFinset f, |lam d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Fintype.piFinset f, (1:ℝ) := sum_le_sum (fun d _ => h d)
      _ = ((∏ i, (f i).card : ℕ) : ℝ) := by simp [Fintype.card_piFinset]
      _ ≤ _ := by
        have z : ∏ i, (f i).card ≤ ∏ _i : Fin k, (f j).card := prod_le_prod hmax
        simp only [prod_const,card_univ,Fintype.card_fin] at z
        exact_mod_cast z
  unfold IntegerTemplate.maynardWeight
  rw [← MaynardSieve.weight_eq_squareWeight]
  change ((∑ d ∈ Fintype.piFinset f, lam d) ^ 2) ^ 2 ≤ ∑ i, ((f i).card:ℝ)^(4*k)
  refine le_trans ?_ (single_le_sum (f:=fun i => ((f i).card:ℝ)^(4*k))
    (fun _ _ => by positivity) hj)
  simpa only [pow_mul, Nat.mul_comm 4 k, show (4:ℕ)=2*2 by rfl, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) b 4

theorem divisor_mean (r : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, (n.divisors.card:ℝ)^r) ≤ X * (1 + Real.log X)^(2^r) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_orderedDivisor_div_le_real (2^r) hX)
    (by linarith : 0 ≤ X))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨a,b⟩ := mem_Ioc.mp hn
  have c := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp b
  have d : (n.divisors.card:ℝ)^r ≤ (orderedDivisor (2^r) n : ℝ) := by
    exact_mod_cast divisor_pow_le_ordered r a
  refine d.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)

theorem w2_mean (hk : 0 < k) (h : ∀ d, |lam d| ≤ 1)
    {t : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ t, 0 ≤ w n ∧ w n ≤ A.maynardWeight lam n)
    {X : ℝ} (hX : 1 ≤ X) (hb : ∀ n ∈ t, ∀ i, (A.primeForm i n:ℝ) ≤ X) :
    (∑ n ∈ t, (w n)^2) ≤ k * X * (1 + Real.log X)^(2^(4*k)) := by
  classical
  calc
    _ ≤ ∑ n ∈ t, ∑ i, ((A.primeForm i n).divisors.card:ℝ)^(4*k) :=
      sum_le_sum (fun n hn => (pow_le_pow_left₀ (hw n hn).1 (hw n hn).2 2).trans
        (w2_point A lam hk h n))
    _ = ∑ i, ∑ n ∈ t, ((A.primeForm i n).divisors.card:ℝ)^(4*k) := sum_comm
    _ ≤ ∑ _ : Fin k, X * (1 + Real.log X)^(2^(4*k)) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_image (f:=fun n : ℕ => (n.divisors.card:ℝ)^(4*k)) (form_inj A i).injOn]
      refine le_trans ?_ (divisor_mean (4*k) hX)
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      exact mem_Ioc.mpr ⟨Nat.succ_pos _,Nat.le_floor (hb n hn i)⟩
    _ = _ := by simp [mul_assoc]

end
end Erdos287.Denominator
