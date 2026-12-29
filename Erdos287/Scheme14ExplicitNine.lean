import Erdos287.Scheme14FiveOutput
import Erdos287.Scheme14NineLock
import Erdos287.Scheme14NineAnalytic

namespace Erdos287.Scheme14
open Finset Real Scheme5 Scheme9Isolation Scheme11Isolation Scheme12ExplicitFar Scheme12FarAssembly
open Scheme13ClosedGRHFar Scheme13FarWindow Scheme12FarCDF
noncomputable section
set_option maxHeartbeats 1400000


theorem nine_explicit (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {M : ℕ} (hM : 2^(tower 22850) ≤ M) : Locked (2856/10000) M :=
  nine_lock (fun _ h _ hn => Scheme14NineAnalytic.nine_pair grh
    (m:=Scheme14NineGrid.m) rfl hn h.slope_pos h.different h.cap) hM

theorem explicit_grh_single_target_2856 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^(tower 22850) ≤ A.max' h.nonempty) :
    (2856/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (5157/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have a := (nine_explicit grh hM).low h rfl
  have m : (0:ℝ) < A.max' h.nonempty := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0 < 2) (h.two_le _ (A.max'_mem _)))
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  rw [le_div_iff₀ m,lt_div_iff₀ m]
  exact ⟨a,lt_trans (mul_lt_mul_of_pos_right (by linarith) m) b⟩

theorem nine_range (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hx : 2^(tower 22850) ≤ X) (lo : (1289/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  combine_range (a:=2856/10000) (r:=1289/1000) (by norm_num) (by norm_num)
    (by linarith [exp_one_gt_d9]) (onset_mono (by decide)) grh
    (fun _ h => nine_explicit grh h) hx lo hi

theorem explicit_grh_isolation_129_100 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hx : 2^(tower 22850) ≤ X) (lo : 129*X ≤ 100*Y) (hi : Y ≤ 100*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have a : (129:ℝ)*X ≤ 100*Y := by exact_mod_cast lo
  have b : (Y:ℝ) ≤ 100*X := by exact_mod_cast hi
  exact nine_range grh hx (by linarith) (by linarith)

theorem density_nine (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (X : ℕ) :
    (7736/10000:ℝ)*X - ((2^(tower 22850) : ℕ) : ℝ) ≤ ((excluded X).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1289) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ X
  intro x hx y l u
  norm_num at l u
  exact nine_range grh hx (by linarith) u

theorem explicit_grh_density_772 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (X : ℕ) :
    (772/1000:ℝ)*X - ((2^(tower 22850) : ℕ) : ℝ) ≤ ((excluded X).card:ℝ) :=
  le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg X)) le_rfl) (density_nine grh X)

end
end Erdos287.Scheme14

