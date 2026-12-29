import Erdos287.Scheme14EffectiveLock
import Erdos287.Scheme14ExplicitDensity
import Erdos287.Scheme14FiveLayout

namespace Erdos287.Scheme14
open Finset Real Scheme5 Scheme9Isolation Scheme11Isolation Scheme12ExplicitFar Scheme12FarAssembly
open Scheme13ClosedGRHFar Scheme13FarWindow Scheme12FarCDF
noncomputable section
set_option maxHeartbeats 1400000

theorem consecutive_five {m N₀ M : ℕ} (F : Layout 1 m) (hsmall : F.D ≤ F.U)
    (h : Supply F N₀) (hn : 1000000 ≤ N₀) (hM : Scheme12ExplicitFar.start F N₀ ≤ M) :
    Locked (2499/10000) M := by
  have a : F.U*(N₀+BThreshold F.U+1) ≤ M := by unfold Scheme12ExplicitFar.start at hM;omega
  have b : 1000000*F.U ≤ M := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 1000000 ≤ N₀+BThreshold F.U+1 by omega)).trans a
  obtain ⟨w,hw,hc⟩ := h _ (trial_bounds F.scale_pos b a).1
  have test := moment_surplus_of_controlled (d:=1) (by decide) (by norm_num) (by norm_num) hc
  obtain ⟨n,mem,g,j,gj,_,pg,pj⟩ := pair_of_moment_surplus (by decide) (by decide) hw test
  obtain ⟨i,pi⟩ := card_pos.mp pg
  obtain ⟨k,pk⟩ := card_pos.mp pj
  let x := pos 1 j-pos 1 g
  have l : 2 ≤ x := by unfold x pos;split_ifs <;> omega
  have u : x ≤ 8 := by unfold x pos;split_ifs <;> omega
  have p : (2499/10000:ℝ)*x ≤ 9996*2/10000 := by
    have : (x:ℝ) ≤ 8 := by exact_mod_cast u
    linarith
  exact locked_hit (by norm_num) p (by omega)
    (common_hit F.scale_pos F.step_pos b a mem l u
      (F.site_bound g i).1 (F.site_bound j k).1 ((F.site_bound g i).2.trans hsmall)
      (F.site_dvd g i) (F.site_dvd j k) (F.spacing g j gj i k)
      (mem_filter.mp pi).2 (mem_filter.mp pk).2)

theorem five_lock (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {M : ℕ} (hM : 2^(tower 4383) ≤ M) : Locked (2499/10000) M := by
  obtain ⟨F,hF,limit⟩ := five_layout
  have s : ∀ N ≥ tower 40000, WindowBounds F N := fun _ hn =>
    window grh (allowance le_rfl constant_one hn) (onset_ten.trans hn) hF rfl (log_onset hn)
  have eq := congrArg (fun k => (2:ℕ)^tower k) (show (4382:ℕ)+1 = 4383 by decide)
  exact consecutive_five F hF.small (supply F s) ((show 1000000 ≤ (10:ℕ)^10 by decide).trans onset_ten)
    ((height_general (h:=4382) (by decide) le_rfl
      (start_le F hF.small hF.lower limit)).trans_eq eq |>.trans hM)

theorem explicit_grh_single_target_2499 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^(tower 4383) ≤ A.max' h.nonempty) :
    (2499/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (4808/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have a := (five_lock grh hM).low h rfl
  have m : (0:ℝ) < A.max' h.nonempty := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0 < 2) (h.two_le _ (A.max'_mem _)))
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  rw [le_div_iff₀ m,lt_div_iff₀ m]
  exact ⟨a,lt_trans (mul_lt_mul_of_pos_right (by linarith) m) b⟩

theorem combine_range {Z : ℕ} {a r : ℝ} (ap : 0 < a) (h1 : 1 ≤ r)
    (margin : 1 ≤ a*r*exp 1) (hZ : 2^(tower 5263) ≤ Z)
    (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (lock : ∀ Y ≥ Z, Locked a Y) {X Y : ℕ}
    (hX : Z ≤ X) (lo : r*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have le := Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) h1).trans lo)
  rcases le_total (Y:ℝ) (2*X) with h|h
  · exact (lock Y (hX.trans le)).exclude ap margin le lo h
  exact far_104 grh (hZ.trans hX) (by exact_mod_cast h) (by exact_mod_cast hi)

theorem five_range (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hx : 2^(tower 5263) ≤ X) (lo : (1473/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  combine_range (a:=2499/10000) (r:=1473/1000) (by norm_num) (by norm_num)
    (by linarith [exp_one_gt_d9]) le_rfl grh
    (fun _ h => five_lock grh ((onset_mono (by decide : 4383 ≤ 5263)).trans h)) hx lo hi

theorem explicit_grh_isolation_148_100 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hx : 2^(tower 5263) ≤ X) (lo : 148*X ≤ 100*Y) (hi : Y ≤ 100*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have a : (148:ℝ)*X ≤ 100*Y := by exact_mod_cast lo
  have b : (Y:ℝ) ≤ 100*X := by exact_mod_cast hi
  exact five_range grh hx (by linarith) (by linarith)

theorem density_five (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (X : ℕ) :
    (6757/10000:ℝ)*X - ((2^(tower 5263) : ℕ) : ℝ) ≤ ((excluded X).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1473) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ X
  intro x hx y l u
  norm_num at l u
  exact five_range grh hx (by linarith) u

theorem explicit_grh_density_672 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (X : ℕ) :
    (672/1000:ℝ)*X - ((2^(tower 5263) : ℕ) : ℝ) ≤ ((excluded X).card:ℝ) :=
  le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg X)) le_rfl) (density_five grh X)

end
end Erdos287.Scheme14

