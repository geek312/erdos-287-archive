import Erdos287.Scheme16FiveATrial
import Erdos287.Scheme16FiveOutput
import Erdos287.Scheme16NineOutput

namespace Erdos287.Scheme16Tuned
open Finset Real Scheme9Isolation Scheme11Isolation Scheme14 Scheme15
open Scheme12ExplicitFar (tower)
open Scheme15Grid (localFactor combine local_pos)
noncomputable section
set_option maxHeartbeats 1800000

variable {M X Y : ℕ}


private theorem dim_le {a b : ℕ} (h : a ≤ b) : 5*2^a ≤ 9*2^b :=
  Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem dim_comparison : 5*(2^525) ≤ 9*Scheme16NineGrid.m := by
  unfold Scheme16NineGrid.m
  exact dim_le (by decide : 525 ≤ 3581)

theorem far_count (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hX : 2^tower 2131 ≤ X) (hlo : 2*X ≤ Y) (hhi : Y ≤ 104*X) :
    Scheme14.Either (5*(2^525)) (factor (5*(2^525))) X Y :=
  far_count_of_trial (fun {_} {_} hF {_} hN => Scheme16FiveATrial.five hF rfl grh hN) hX hlo hhi

theorem many_five_Z2128 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hM : 2^tower 2128 ≤ M) : Many (5*(2^525)) (2499/10000) M :=
  five (fun _ hf _ hn => Scheme16FiveATrial.five hf rfl grh hn) hM

theorem explicit_grh_five_Z2128 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {A : Finset ℕ} (h : IsExceptionalSet A) (hM : 2^tower 2128 ≤ A.max' h.nonempty) :
    (2499/10000:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1) / A.max' h.nonempty ∧
    (4808/10000:ℝ) < (A.card:ℝ)/A.max' h.nonempty := by
  have hp := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hM
  have a := ((many_five_Z2128 grh hM).locked hp).low h rfl
  have e : (7389:ℝ)/1000 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have b := arity_of_minimum h (by linarith) a
  have pos : 0 < (A.max' h.nonempty:ℝ) := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ pos, lt_div_iff₀ pos]
  exact ⟨a, lt_trans (mul_lt_mul_of_pos_right (by linarith) pos) b⟩

private theorem lower_scale {r : ℝ} (hr : 1 ≤ r) (lo : r*X ≤ Y) : X ≤ Y :=
  Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) hr).trans lo)

private theorem two_le {h : ℕ} (hx : 2^tower h ≤ X) : 2 ≤ X :=
  (Nat.le_self_pow (tower_pos h).ne' 2).trans hx

private theorem range_margin_five : 1 < (2499/10000:ℝ)*(1473/1000)*exp 1 := by
  linarith [exp_one_gt_d9]

private theorem range_margin_nine : 1 < (2856/10000:ℝ)*(1289/1000)*exp 1 := by
  linarith [exp_one_gt_d9]

theorem explicit_grh_two_scale_1473_Z2131 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 2131 ≤ X) (lo : (1473/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    Either (5*(2^525)) (localFactor (5*(2^525))) X Y := by
  have hY := ((onset_mono (by decide : 2128 ≤ 2131)).trans hx).trans
    (lower_scale (by norm_num) lo)
  exact combine (many_five_Z2128 grh hY) (by norm_num) (by norm_num)
    range_margin_five (two_le hx) lo le_rfl
    (fun h => far_count grh hx h (by exact_mod_cast hi))

theorem explicit_grh_two_scale_1289_Z14382 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 14382 ≤ X) (lo : (1289/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    Either (9*Scheme16NineGrid.m) (localFactor (9*Scheme16NineGrid.m)) X Y := by
  have hY := hx.trans (lower_scale (by norm_num) lo)
  have hX := (onset_mono (by decide : 2131 ≤ 14382)).trans hx
  exact combine (many_nine_Z14382 grh hY) (by norm_num) (by norm_num)
    range_margin_nine (two_le hx) lo dim_comparison
    (fun h => far_count grh hX h (by exact_mod_cast hi))


theorem excludes_of_either {K : ℕ} (x : 2 ≤ X) (y : X ≤ Y)
    (hit : Either K (localFactor K) X Y) : ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  rintro ⟨ex,ey⟩
  rcases hit with hx|hy
  · exact Scheme14Entropy.pack_excludes (local_pos _) (by omega) hx ex
  · exact Scheme14Entropy.pack_excludes (local_pos _) (by omega) hy ey

theorem explicit_grh_isolation_1473_Z2131 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 2131 ≤ X) (lo : (1473/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  excludes_of_either (two_le hx) (lower_scale (by norm_num) lo)
    (explicit_grh_two_scale_1473_Z2131 grh hx lo hi)

theorem explicit_grh_isolation_1289_Z14382 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 14382 ≤ X) (lo : (1289/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  excludes_of_either (two_le hx) (lower_scale (by norm_num) lo)
    (explicit_grh_two_scale_1289_Z14382 grh hx lo hi)

theorem explicit_grh_density_6757_Z2131 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (N : ℕ) :
    (6757/10000:ℝ)*N - ((2^(tower 2131) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1473) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ N
  intro x hx y l u
  norm_num at l u
  exact explicit_grh_isolation_1473_Z2131 grh hx (by linarith) u

theorem explicit_grh_density_7736_Z14382 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (N : ℕ) :
    (7736/10000:ℝ)*N - ((2^(tower 14382) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1289) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ N
  intro x hx y l u
  norm_num at l u
  exact explicit_grh_isolation_1289_Z14382 grh hx (by linarith) u


theorem tuned_five_and_nine_row_effective_exclusions
    (grh : GRHPrimeDiscrepancyBound 1 (10^10)) :
    (∀ N : ℕ, (6757/10000:ℝ)*N - ((2^(tower 2131) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ)) ∧
    (∀ N : ℕ, (7736/10000:ℝ)*N - ((2^(tower 14382) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ)) ∧
    (∀ X Y : ℕ, 2^tower 2131 ≤ X → (1473/1000:ℝ)*X ≤ Y → (Y:ℝ) ≤ 104*X →
      Either (5*(2^525)) (localFactor (5*(2^525))) X Y) ∧
    (∀ X Y : ℕ, 2^tower 14382 ≤ X → (1289/1000:ℝ)*X ≤ Y → (Y:ℝ) ≤ 104*X →
      Either (9*Scheme16NineGrid.m) (localFactor (9*Scheme16NineGrid.m)) X Y) :=
  ⟨explicit_grh_density_6757_Z2131 grh, explicit_grh_density_7736_Z14382 grh,
    fun _ _ => explicit_grh_two_scale_1473_Z2131 grh, fun _ _ => explicit_grh_two_scale_1289_Z14382 grh⟩

end
end Erdos287.Scheme16Tuned
