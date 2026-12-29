import Mathlib

namespace Erdos287GapTheory.AffineSieve
open Finset

noncomputable def admissibleR (P : ℕ) (T : ℝ) : Finset ℕ :=
  (Icc 1 ⌊T⌋₊).filter fun r => Squarefree r ∧ r.Coprime P

/-- Unscaled logarithms: the remaining slack is log T, the accumulated
sum of squares is z. The product support is enforced at each recursive call. -/
noncomputable def basisMoment (P a b : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, T, z => (Real.log T)^a*z^b
  | m+1, T, z => ∑ r ∈ admissibleR P T,
      basisMoment P a b m (T/r) (z+(Real.log r)^2) / r.totient

theorem basis_translate (P a b m : ℕ) (T z w : ℝ) :
    basisMoment P a b m T (z+w) =
    ∑ j ∈ range (b+1), (b.choose j:ℝ)*w^j*basisMoment P a (b-j) m T z := by
  induction m generalizing T z w with
  | zero =>
    simp only [basisMoment,add_comm z w,add_pow,Finset.mul_sum]
    apply sum_congr rfl; intro j _; ring
  | succ m ih =>
    simp only [basisMoment]
    simp_rw [show ∀ r : ℕ, z+w+(Real.log r)^2 = (z+(Real.log r)^2)+w by intro r; ring]
    simp_rw [ih,Finset.sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro r _; ring

theorem peel_coordinate (P a b m : ℕ) (T : ℝ) :
    basisMoment P a b (m+1) T 0 =
      ∑ j ∈ range (b+1), (b.choose j:ℝ) *
        ∑ r ∈ admissibleR P T, (Real.log r)^(2*j) / r.totient *
          basisMoment P a (b-j) m (T/r) 0 := by
  rw [basisMoment]
  simp_rw [basis_translate P a b m _ 0,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  rw [← pow_mul]
  ring

theorem basis_pair_count : (∑ b ∈ range 16, (31-2*b:ℕ)) = 256 := by decide

end Erdos287GapTheory.AffineSieve
