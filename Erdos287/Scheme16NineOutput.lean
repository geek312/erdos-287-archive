import Erdos287.Scheme16NineGrid
import Erdos287.Scheme15Consecutive
import Erdos287.Scheme16NineATrial
import Erdos287.Scheme15GridOutput

/-! Simultaneous disjoint pair counts at the compressed thresholds. -/
namespace Erdos287.Scheme16Tuned
open Scheme15 Scheme5
open Scheme12ExplicitFar (tower)
noncomputable section
set_option maxHeartbeats 1400000

open Scheme14NineGrid (Layout Good slopes tower_mono) in
open Scheme16NineGrid (m nine_layout) in
theorem nine {M : ℕ}
    (s : ∀ F : Layout m, Good F → ∀ N ≥ tower 240000, Scheme15Trial.Good 2 (slopes F) N)
    (big : 2^tower 14382 ≤ M) : Many (9*m) (2856/10000) M := by
  obtain ⟨F,gf,lim,sb⟩ := nine_layout
  have sm := lim.trans (tower_mono (by decide : 17966 ≤ 240000))
  refine consecutive (h:=14382) (t:=240000) (d:=2) F.site gf.lower F.step_pos sm (by decide)
    (by decide) (by decide) sb big ?_ ?_ (s F gf)
  · intro g i
    exact ⟨(F.site_bound g i).1,(F.site_bound g i).2,
      (F.site_bound g i).2.trans gf.small,F.site_dvd g i⟩
  intro g h gh valid i j
  unfold ValidDiff at valid
  rw [Nat.dist_eq_sub_of_le gh.le] at valid
  have u : h.val - g.val ≤ 7 := valid.2
  refine ⟨h.val-g.val,valid.1,by omega,?_,F.spacing g h gh i j⟩
  have : ((h.val-g.val:ℕ):ℝ) ≤ 7 := by exact_mod_cast u
  linarith only [this]

open Finset Real Scheme9Isolation Scheme11Isolation Scheme14
variable {M : ℕ}

theorem many_nine_Z14382 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hM : 2^tower 14382 ≤ M) : Many (9*Scheme16NineGrid.m) (2856/10000) M :=
  nine (fun _ hf _ hn => Scheme16NineATrial.nine grh
    (m:=Scheme16NineGrid.m) rfl hn hf.slope_pos hf.different hf.cap) hM

theorem explicit_grh_nine_Z14382 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 14382 ≤ A.max' h.nonempty) :
    (2856/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (5157/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have hp := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hM
  have a := ((many_nine_Z14382 grh hM).locked hp).low h rfl
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  have pos : 0 < (A.max' h.nonempty:ℝ) := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ pos, lt_div_iff₀ pos]
  exact ⟨a, lt_trans (mul_lt_mul_of_pos_right (by linarith) pos) b⟩

end
end Erdos287.Scheme16Tuned
