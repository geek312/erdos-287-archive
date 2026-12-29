import Erdos287.Scheme17ThirteenGrid
import Erdos287.Scheme17ThirteenTrial
import Erdos287.Scheme17ThirteenTransfer
import Erdos287.Scheme16TunedTowers

/-! At the thirteen-row threshold the short range uses spacing 3
to 10. The five-row far construction supplies the remaining ratios. -/
namespace Erdos287.Scheme17Thirteen
open Finset Real Scheme5 Scheme9Isolation Scheme11Isolation Scheme14 Scheme15
open Scheme12ExplicitFar (tower)
open Scheme15Grid (localFactor)
open Scheme17ThirteenGrid (m)
noncomputable section
set_option maxHeartbeats 1800000

variable {M X Y : ℕ}

theorem many_thirteen_Z45546 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (big : 2^tower 45546 ≤ M) : Many (13*m) (29988/100000) M := by
  obtain ⟨F,gf,lim,sb⟩ := Scheme17ThirteenGrid.thirteen_layout
  have sm := lim.trans (Scheme14NineGrid.tower_mono (by decide : 56857 ≤ 240000))
  refine Scheme17ThirteenTransfer.consecutive (h:=45546) (t:=300000) (d:=3)
    F.site gf.lower F.step_pos sm (by decide) (by decide) (by decide) sb big ?_ ?_ ?_
  · intro g i
    exact ⟨(F.site_bound g i).1,(F.site_bound g i).2,
      (F.site_bound g i).2.trans gf.small,F.site_dvd g i⟩
  · intro g h gh valid i j
    unfold ValidDiff at valid
    rw [Nat.dist_eq_sub_of_le gh.le] at valid
    have u : h.val - g.val ≤ 10 := valid.2
    refine ⟨h.val-g.val,valid.1,u,?_,F.spacing g h gh i j⟩
    have : ((h.val-g.val:ℕ):ℝ) ≤ 10 := by exact_mod_cast u
    linarith only [this]
  intro N hn
  exact Scheme17ThirteenTrial.thirteen grh (m:=m) rfl hn gf.slope_pos gf.different gf.cap

theorem explicit_grh_thirteen_Z45546 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 45546 ≤ A.max' h.nonempty) :
    (2998/10000:ℝ) < ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (5323/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have hp := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hM
  have a := ((many_thirteen_Z45546 grh hM).locked hp).low h rfl
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  have pos : 0 < (A.max' h.nonempty:ℝ) := Nat.cast_pos.mpr hp
  rw [lt_div_iff₀ pos,lt_div_iff₀ pos]
  exact ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) pos) a,
    lt_trans (mul_lt_mul_of_pos_right (by linarith) pos) b⟩

private theorem dim_le {a b : ℕ} (h : a ≤ b) : 5*2^a ≤ 13*2^b :=
  Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem dimension_comparison : 5*(2^525) ≤ 13*m := by
  unfold Scheme17ThirteenGrid.m
  exact dim_le (by decide : 525 ≤ 11308)

private theorem lower_scale (lo : (1227/1000:ℝ)*X ≤ Y) : X ≤ Y :=
  Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X)
    (show (1:ℝ) ≤ 1227/1000 by norm_num)).trans lo)

private theorem two_le {h : ℕ} (hx : 2^tower h ≤ X) : 2 ≤ X :=
  (Nat.le_self_pow (tower_pos h).ne' 2).trans hx

/-- A family of disjoint omitted pairs of size at least
localFactor(K) times M/(1+log M)^(17K) at one of the two scales. -/
theorem explicit_grh_two_scale_1227_Z45546 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 45546 ≤ X) (lo : (1227/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    Either (13*m) (localFactor (13*m)) X Y := by
  have hY := hx.trans (lower_scale lo)
  have hX := (onset_mono (by decide : 2131 ≤ 45546)).trans hx
  have margin : 1 < (29988/100000:ℝ)*(1227/1000)*exp 1 := by
    linarith [exp_one_gt_d9]
  exact Scheme15Grid.combine (many_thirteen_Z45546 grh hY) (by norm_num) (by norm_num)
    margin (two_le hx) lo dimension_comparison
    (fun h => Scheme16Tuned.far_count grh hX h (by exact_mod_cast hi))

theorem explicit_grh_isolation_1227_Z45546 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 45546 ≤ X) (lo : (1227/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  Scheme16Tuned.excludes_of_either (two_le hx) (lower_scale lo)
    (explicit_grh_two_scale_1227_Z45546 grh hx lo hi)

theorem explicit_grh_density_8131_Z45546 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (N : ℕ) :
    (8131/10000:ℝ)*N - ((2^(tower 45546) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1227) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ N
  intro x hx y l u
  norm_num at l u
  exact explicit_grh_isolation_1227_Z45546 grh hx (by linarith) u

end
end Erdos287.Scheme17Thirteen
