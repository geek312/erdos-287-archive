import Erdos287.Scheme15Boxes

namespace Erdos287.Scheme16Root
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1600000
open Scheme13RootReindex Scheme13LabelResidue Scheme13RationalShift Scheme13Mertens
open Scheme12AuxModel (Sites)
open Scheme11Grouped Scheme15Spectral
open scoped Classical

theorem weight_one {L : ℝ} {f : ℕ → ℝ} (main : MainWeight L f)
    (r : ℕ) (hr : 0 < r) (hl : (r:ℝ) ≤ L) : |f r| ≤ 1 := by
  have h : (1:ℝ) ≤ L := le_trans (by exact_mod_cast hr) hl
  obtain ⟨I,ii,v,l,b,vb,lb,bb,e⟩ := main.2 1 L le_rfl h (one_mul L)
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans vb)
  intro i _
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [ArithmeticFunction.mul_apply,sum_eq_single_of_mem (1,r)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hr.ne'⟩)]
  · rw [abs_mul]
    simpa [Real.norm_eq_abs] using mul_le_mul ((lb i).2 1) ((bb i).2 r) (norm_nonneg _) zero_le_one
  rintro ⟨d,k⟩ hd ne
  change l i d * b i k = 0
  by_cases hd' : l i d = 0
  · rw [hd',zero_mul]
  have small : d ≤ 1 := by exact_mod_cast (lb i).1 d hd'
  have dr : d * k = r := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have dp := Nat.pos_of_mul_pos_right (dr.trans_gt hr)
  have : d = 1 := by omega
  subst d
  simp only [one_mul] at dr
  exact (ne (Prod.ext rfl dr)).elim

theorem weight_divisor {L : ℝ} {f : ℕ → ℝ} (main : MainWeight L f)
    (r : ℕ) (hr : 0 < r) (hl : (r:ℝ) ≤ L) : |f r| ≤ (r.divisors.card : ℝ) :=
  (weight_one main r hr hl).trans (by
    exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hr.ne'⟩)

end
end Erdos287.Scheme16Root
