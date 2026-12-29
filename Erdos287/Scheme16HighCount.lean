import Erdos287.Scheme15BandConflict
import Erdos287.Scheme15BandThreshold

namespace Erdos287.Scheme16High
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Band Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open Scheme15Smooth

variable {M T : ℕ}

/-- A prime or a higher power in the part of the descent above the square root. -/
def Active (t : ℕ) := ∃ p b : ℕ, p.Prime ∧ t=p^(b+1)

theorem above {t : ℕ} (lt : Nat.sqrt M < t) : √(M:ℝ) < t := by
  apply Real.sqrt_lt' (by exact_mod_cast (Nat.zero_le _).trans_lt lt) |>.mpr
  rw [sq]
  exact_mod_cast Nat.sqrt_lt.mp lt

theorem large_primes (m : 0 < M) (T : ℕ) :
    (((Ioc (Nat.sqrt M) T).filter Nat.Prime).card:ℝ)*log M ≤ 4*T := by
  let S := (Ioc (Nat.sqrt M) T).filter Nat.Prime
  have a : (S.card:ℝ)*log M ≤ 2*∑ t ∈ S,log (t:ℝ) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t ht
    have l : M < t^2 := by rw [sq];exact Nat.sqrt_lt.mp (mem_Ioc.mp (mem_filter.mp ht).1).1
    have h := log_le_log (Nat.cast_pos.mpr m) (show (M:ℝ)≤(t:ℝ)^2 by exact_mod_cast l.le)
    simpa [Real.log_pow] using h
  have b : (∑ t ∈ S,log (t:ℝ)) ≤ Chebyshev.theta (T:ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i h
      obtain ⟨j,p⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp j).2⟩,p⟩
    · intro i h _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_le)
  have c : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  exact a.trans ((mul_le_mul_of_nonneg_left
    ((b.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg T))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

theorem count_rows (m : 1 < M) (small : log M ≤ √(√(M:ℝ))) (T : ℕ) :
    (((Ioc (Nat.sqrt M) T).filter Active).card:ℝ)*log M ≤ 12*T := by
  let P := (Ioc (Nat.sqrt M) T).filter Nat.Prime
  let Q := (Ioc 0 T).filter (proper (√(M:ℝ)))
  have sub : (Ioc (Nat.sqrt M) T).filter Active ⊆ P ∪ Q := by
    intro t ht
    obtain ⟨i,p,b,hp,e⟩ := mem_filter.mp ht
    obtain ⟨lo,hi⟩ := mem_Ioc.mp i
    cases b with
    | zero =>
      simp at e
      exact mem_union_left _ (mem_filter.mpr ⟨i,e.symm ▸ hp⟩)
    | succ b =>
      refine mem_union_right _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt lo,hi⟩,
          p,b+1+1,hp,by omega,dvd_of_eq e.symm,?_⟩)
      have := above lo
      simpa only [e,Nat.cast_pow] using this
  have c := (card_le_card sub).trans (card_union_le _ _)
  have m1 : 1 < (M:ℝ) := by exact_mod_cast m
  have l := log_pos m1
  have b : (Q.card:ℝ)*log M ≤ 8*T := by
    have r := proper_count (Real.one_le_sqrt.mpr m1.le) T
    exact (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
      ((le_div_iff₀ (l.trans_le small)).mp r)
  calc
    _ ≤ ((P.card:ℝ)+Q.card)*log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast c) l.le
    _ ≤ _ := by rw [add_mul];linarith only [b,show (P.card:ℝ)*log M ≤ 4*T from large_primes (by omega) T]

end
end Erdos287.Scheme16High
