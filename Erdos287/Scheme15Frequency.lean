import Erdos287.Scheme15CompletionStep
namespace Erdos287.Scheme15Pool
open Real Filter Finset Scheme15Completion
noncomputable section
set_option maxHeartbeats 1000000

def Remote (M : ℕ) (P : Finset ℕ) (h : ℤ) :=
  P.filter (fun n : ℕ => (M:ℝ)^(-(1:ℝ)/3) ≤ |(h:ℝ)/n - round ((h:ℝ)/n)|)

theorem remote_neg (M : ℕ) (P : Finset ℕ) (h : ℤ) :
    Remote M P (-h) = Remote M P h := by
  ext n
  simp only [Remote,mem_filter,Int.cast_neg,neg_div]
  have t (x : ℝ) : |-x - round (-x)| ≤ |x-round x| := by
    refine (round_le (-x) (-round x)).trans_eq ?_
    rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
  have e := le_antisymm (t ((h:ℝ)/n)) (by simpa using t (-((h:ℝ)/n)))
  rw [e]

theorem quadratic_bound {M : ℕ} {h : ℤ} {P : Finset ℕ} (mp : 0 < M)
    (x : (M:ℝ)^((17:ℝ)/20) < ((Remote M P h).card:ℝ)) :
    (M:ℝ)^((11:ℝ)/60) ≤ ∑ n ∈ P, |(h:ℝ)/n-round ((h:ℝ)/n)|^2 := by
  let t := (M:ℝ)^(-(1:ℝ)/3)
  calc
    _ = (M:ℝ)^((17:ℝ)/20)*t^2 := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ ∑ _ ∈ Remote M P h, t^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right x.le (sq_nonneg _)
    _ ≤ ∑ n ∈ Remote M P h, |(h:ℝ)/n-round ((h:ℝ)/n)|^2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity)
        (mem_filter.mp hn).2 _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end
end Erdos287.Scheme15Pool
