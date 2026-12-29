import Erdos287.Scheme15GridQuantity
import Erdos287.Scheme15GridNear
import Erdos287.Scheme15FarQuantity
import Erdos287.Scheme15TrialNine
import Erdos287.Scheme14ExplicitNine

/-! The consecutive grids give effective quantitative conclusions
and sharpen the two bounds for any single exceptional set. -/
namespace Erdos287.Scheme15
open Finset Real Scheme9Isolation Scheme11Isolation Scheme14
open Scheme12ExplicitFar (tower)
open Scheme12SparseGrid (m)
noncomputable section
set_option maxHeartbeats 1400000

variable {M X Y : ℕ}

theorem many_five_Z3510 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hM : 2^tower 3510 ≤ M) : Many (5*m) (2499/10000) M :=
  Scheme15Grid.five (fun _ hf _ hn => Scheme15Trial.five hf rfl grh hn) hM

theorem many_nine_Z18346 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hM : 2^tower 18346 ≤ M) : Many (9*Scheme14NineGrid.m) (2856/10000) M :=
  Scheme15Grid.nine (fun _ hf _ hn => Scheme15Trial.nine grh
    (m:=Scheme14NineGrid.m) rfl hn hf.slope_pos hf.different hf.cap) hM

theorem explicit_grh_five_Z3510 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 3510 ≤ A.max' h.nonempty) :
    (2499/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (4808/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have hp := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hM
  have a := ((many_five_Z3510 grh hM).locked hp).low h rfl
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  have pos : 0 < (A.max' h.nonempty:ℝ) := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ pos, lt_div_iff₀ pos]
  exact ⟨a, lt_trans (mul_lt_mul_of_pos_right (by linarith) pos) b⟩

theorem explicit_grh_nine_Z18346 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 18346 ≤ A.max' h.nonempty) :
    (2856/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (5157/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have hp := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hM
  have a := ((many_nine_Z18346 grh hM).locked hp).low h rfl
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  have pos : 0 < (A.max' h.nonempty:ℝ) := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ pos, lt_div_iff₀ pos]
  exact ⟨a, lt_trans (mul_lt_mul_of_pos_right (by linarith) pos) b⟩

theorem explicit_grh_five_Z3511 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 3511 ≤ A.max' h.nonempty) :
    (2499/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (4808/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty :=
  explicit_grh_five_Z3510 grh h ((onset_mono (by decide : 3510 ≤ 3511)).trans hM)

theorem explicit_grh_nine_Z18348 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 18348 ≤ A.max' h.nonempty) :
    (2856/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (5157/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty :=
  explicit_grh_nine_Z18346 grh h ((onset_mono (by decide : 18346 ≤ 18348)).trans hM)

end
end Erdos287.Scheme15
