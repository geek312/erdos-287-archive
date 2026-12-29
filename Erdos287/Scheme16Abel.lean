import Erdos287.Scheme15ExactCompletionTheorem

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion 
noncomputable section
set_option maxHeartbeats 1600000

variable {a M : ℕ} {S T : Finset ℕ} {r b : ℝ}

def pref (S : Finset ℕ) (n : ℕ) := (S.filter (· ≤ n)).card

def dropWt (n : ℕ) : ℝ := 1/(n:ℝ) - 1/((n:ℝ)+1)

theorem telescoping (ha : a ≤ M) :
    ∑ n ∈ Icc a M, dropWt n = 1/(a:ℝ) - 1/((M:ℝ)+1) := by
  let f := fun n : ℕ => -(1/(n:ℝ))
  simp only [show dropWt = fun n => f (n+1)-f n by
    ext n; simp [dropWt,f]; ring, sum_Icc_sub ha]
  simp [f];ring

theorem abel (hs : S ⊆ Icc a M) :
    (mass S:ℝ) = S.card * (1/((M:ℝ)+1)) + ∑ n ∈ Icc a M, pref S n * dropWt n := by
  rw [cast_mass]
  have e (n : ℕ) : (pref S n:ℝ) * dropWt n =
      ∑ j ∈ S, if j ≤ n then dropWt n else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
  simp_rw [e]
  rw [sum_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨aj,jm⟩ := mem_Icc.mp (hs hj)
  have u : (Icc a M).filter (j ≤ ·) = Icc j M := by
    ext n; simp; omega
  rw [← sum_filter,u,telescoping jm]
  ring

theorem weighted_lower (ha : 0 < a) (hm : a ≤ M)
    (hs : S ⊆ Icc a M) (ht : T ⊆ Icc a M)
    (h : ∀ n ∈ Icc a M, r * (pref T n:ℝ) - b ≤ (pref S n:ℝ)) :
    r * (mass T:ℝ) - b / a ≤ (mass S:ℝ) := by
  have ec (U : Finset ℕ) (u : U ⊆ Icc a M) : pref U M = U.card := by
    unfold pref; rw [filter_true_of_mem (fun n hn => (mem_Icc.mp (u hn)).2)]
  have hm' := h M (mem_Icc.mpr ⟨hm,le_rfl⟩)
  rw [ec _ hs,ec _ ht] at hm'
  have q := mul_le_mul_of_nonneg_right hm' (show (0:ℝ) ≤ 1/((M:ℝ)+1) by positivity)
  have z : ∑ n ∈ Icc a M, (r * (pref T n:ℝ) - b) * dropWt n ≤
      ∑ n ∈ Icc a M, pref S n * dropWt n := by
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (h n hn) ?_
    exact sub_nonneg.mpr (one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (ha.trans_le (mem_Icc.mp hn).1)) (by linarith))
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,telescoping hm] at z
  rw [abel hs,abel ht,div_eq_mul_one_div b (a:ℝ)]
  linarith

theorem weighted_upper (ha : 0 < a) (hm : a ≤ M)
    (hs : S ⊆ Icc a M) (ht : T ⊆ Icc a M)
    (h : ∀ n ∈ Icc a M, (pref S n:ℝ) ≤ r * (pref T n:ℝ) + b) :
    (mass S:ℝ) ≤ r * (mass T:ℝ) + b / a := by
  have ec (U : Finset ℕ) (u : U ⊆ Icc a M) : pref U M = U.card := by
    unfold pref; rw [filter_true_of_mem (fun n hn => (mem_Icc.mp (u hn)).2)]
  have hm' := h M (mem_Icc.mpr ⟨hm,le_rfl⟩)
  rw [ec _ hs,ec _ ht] at hm'
  have q := mul_le_mul_of_nonneg_right hm' (show (0:ℝ) ≤ 1/((M:ℝ)+1) by positivity)
  have z : ∑ n ∈ Icc a M, pref S n * dropWt n ≤
      ∑ n ∈ Icc a M, (r * (pref T n:ℝ) + b) * dropWt n := by
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (h n hn) ?_
    exact sub_nonneg.mpr (one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (ha.trans_le (mem_Icc.mp hn).1)) (by linarith))
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,telescoping hm] at z
  rw [abel hs,abel ht,div_eq_mul_one_div b (a:ℝ)]
  linarith

theorem pref_all {n : ℕ} (lo : a ≤ n) (hi : n ≤ M) :
    (pref (Icc a M) n:ℝ) = n + 1 - (a:ℝ) := by
  have u : (Icc a M).filter (· ≤ n) = Icc a n := by ext; simp; omega
  rw [pref,u,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]

end
end Erdos287.Scheme16
