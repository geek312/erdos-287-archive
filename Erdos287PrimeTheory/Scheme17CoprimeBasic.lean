import Erdos287PrimeTheory.Scheme17Summatory
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Exact finite hyperbola identities. The cutoff X = L² permits a direct
bound on the weighted Möbius sum without assuming its limiting constant. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

private theorem positive_segment (X : ℕ) : Ioc 0 X = Icc 1 X := by
  ext
  simp only [mem_Ioc,mem_Icc]
  omega

theorem sum_mul_Icc (h g : ArithmeticFunction ℝ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (h*g) n = ∑ d ∈ Icc 1 X, h d * ∑ j ∈ Icc 1 (X/d), g j := by
  simpa only [positive_segment] using sum_Ioc_mul_eq_sum_sum h g X

theorem mu_floor_sum {X : ℕ} (hx : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (μ n:ℝ) * ((X/n:ℕ):ℝ) = 1 := by
  have e := (sum_Ioc_mul_zeta_eq_sum μ X).symm
  rw [moebius_mul_coe_zeta,positive_segment] at e
  simp only [ArithmeticFunction.one_apply] at e
  have v : (∑ n ∈ Icc 1 X, μ n * ((X/n:ℕ):ℤ)) = 1 := by
    simpa [hx] using e
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_one] using congrArg (Int.cast (R:=ℝ)) v

def MertensR (X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, (μ n:ℝ)

def muOver (X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, (μ n:ℝ) / n

theorem square_hyperbola {L : ℕ} (hl : 1 ≤ L) :
    (∑ d ∈ Icc 1 L, (μ d:ℝ) * ((L^2/d : ℕ):ℝ)) +
      (∑ j ∈ Icc 1 L, (MertensR (L^2/j)-MertensR L)) = 1 := by
  let f : ArithmeticFunction ℝ := ⟨(fun n => if n ≤ L then 0 else (μ n:ℝ)),by simp⟩
  have h : (∑ d ∈ Icc 1 (L^2), f d * ((L^2/d:ℕ):ℝ)) =
      ∑ j ∈ Icc 1 (L^2), ∑ n ∈ Icc 1 (L^2/j), f n := by
    have e := (sum_Ioc_mul_zeta_eq_sum f (L^2)).symm
    rw [positive_segment,mul_comm,sum_mul_Icc] at e
    refine e.trans (sum_congr rfl ?_)
    intro j hj
    have jn : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
    simp [natCoe_apply, jn]
  have sub : Icc 1 L ⊆ Icc 1 (L^2) := Icc_subset_Icc le_rfl
    (Nat.le_self_pow (by decide) _)
  have t : (∑ j ∈ Icc 1 L, (MertensR (L^2/j)-MertensR L)) =
      ∑ j ∈ Icc 1 (L^2), ∑ n ∈ Icc 1 (L^2/j), f n := by
    refine Eq.trans ?_ (sum_subset sub ?_)
    · apply sum_congr rfl
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      have le : L ≤ L^2/j := (Nat.le_div_iff_mul_le lo).mpr
        (by rw [sq]; exact Nat.mul_le_mul_left _ hi)
      have small : Icc 1 L ⊆ Icc 1 (L^2/j) := Icc_subset_Icc le_rfl le
      have v : (Icc 1 (L^2/j)).filter (· ≤ L) = Icc 1 L := by
        ext; simp only [mem_filter,mem_Icc];omega
      unfold MertensR
      conv_lhs => rhs; rw [← v,sum_filter]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      change _ = if i ≤ L then 0 else (μ i:ℝ)
      split <;> simp
    · intro j hj notin
      apply sum_eq_zero
      intro n hn
      have ge : L ≤ j := by simp only [mem_Icc] at hj notin; omega
      have lo := Nat.div_le_div_left (a:=L^2) ge hl
      rw [sq,Nat.mul_div_cancel _ hl,← sq] at lo
      exact if_pos ((mem_Icc.mp hn).2.trans lo)
  rw [t,← h]
  have v : (Icc 1 (L^2)).filter (· ≤ L) = Icc 1 L := by
    have := Nat.le_self_pow (by decide : 2≠0) L
    ext; simp only [mem_filter,mem_Icc];omega
  conv_lhs => lhs; rw [← v,sum_filter]
  rw [← sum_add_distrib]
  refine Eq.trans ?_ (mu_floor_sum (X:=L^2) (one_le_pow₀ hl))
  apply sum_congr rfl
  intro d hd
  change _ + (if d ≤ L then 0 else (μ d:ℝ)) * _ = _
  split <;> simp

end
end Erdos287PrimeTheory.Fusion
