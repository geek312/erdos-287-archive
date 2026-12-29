import Erdos287PrimeTheory.Scheme17MovingPieces

/-! The short convolution and its singleton boundary at m = D r. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {N U t B r D : ℕ} {c : ℝ}

theorem initial_eq (c : ℝ) (N U t r : ℕ) (tp : 0 < t) (tn : t ≤ N) :
    column c N t (initial U r) =
      (smallMu U r:ℝ) * (2*rhoPlus c N t - region c N U t (fun _ => True)) := by
  have eq : ∑ m ∈ Icc 1 N, (if m = t then rhoPlus c N m else 0) =
      rhoPlus c N t := by
    rw [sum_ite_eq',if_pos (mem_Icc.mpr ⟨tp,tn⟩)]
  rw [column,← eq,region,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases d : t ∣ m
  · have iff : m/t = 1 ↔ m = t := by rw [Nat.div_eq_iff_eq_mul_left tp d,one_mul]
    by_cases h : m = t
    · simp [initial,layer,h,Nat.div_self tp]; ring
    simp [d,initial,layer,h,mt iff.mp h]; ring
  have miss : m ≠ t := by rintro rfl; exact d (dvd_refl _)
  simp [d,layer,miss]

theorem initial_bound (h : Estimates c N U B)
    (dp : 0 < D) (ds : (D:ℝ) ≤ (N:ℝ)^(4/7:ℝ)) (rp : 0 < r) :
    |column c N (D*r) (initial U r)| ≤ 7 * gain N B * wt (D*r) := by
  have gn := gain_nn (B:=B) h.logBound
  have tn := wt_nonneg (D*r)
  by_cases small : r ≤ U
  · have row : ShortRow N (D*r) := by
      have nr : 1 ≤ (N:ℝ) := by exact_mod_cast h.pos
      refine ⟨Nat.mul_pos dp rp,?_⟩
      rw [Nat.cast_mul]
      apply le_trans (mul_le_mul ds ((Nat.cast_le.mpr small).trans h.small)
        (Nat.cast_nonneg _) (by positivity))
      rw [← rpow_add (zero_lt_one.trans_le nr)]
      exact rpow_le_rpow_of_exponent_le nr (by norm_num)
    have dn := Nat.cast_le.mp (row.2.trans (below h.pos (by norm_num)))
    rw [initial_eq c N U (D*r) r row.1 dn,
      show smallMu U r = μ r by exact if_pos small,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mu_bound r)).trans
      ((abs_sub _ _).trans ?_)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have reg := region_bound h row all_pieces
    push_cast at reg
    linarith only [atom_bound h row,reg]
  have z : column c N (D*r) (initial U r) = 0 := by
    have zero : smallMu U r = 0 := if_neg small
    simp [column,initial,zero]
  rw [z,abs_zero]
  positivity

end Moving

end
end Erdos287PrimeTheory.Fusion
