import Erdos287.Scheme15GridOutput

/-! Uniform two-scale counting and finite exclusion inequalities.
The larger ratio range uses the same trial on a sparse selection of rows. -/
namespace Erdos287.Scheme15
open Real Scheme9Isolation Scheme11Isolation Scheme14
open Scheme12ExplicitFar (tower)
open Scheme12SparseGrid (m)
open Scheme15Grid (localFactor combine dim_comparison)
noncomputable section
set_option maxHeartbeats 1400000

variable {X Y : ℕ}

private theorem lower_scale {r : ℝ} (hr : 1 ≤ r) (lo : r*X ≤ Y) : X ≤ Y :=
  Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) hr).trans lo)

private theorem two_le {h : ℕ} (hx : 2^tower h ≤ X) : 2 ≤ X :=
  (Nat.le_self_pow (tower_pos h).ne' 2).trans hx

private theorem range_margin_five : 1 < (2499/10000:ℝ)*(1473/1000)*exp 1 := by
  linarith [exp_one_gt_d9]

private theorem range_margin_nine : 1 < (2856/10000:ℝ)*(1289/1000)*exp 1 := by
  linarith [exp_one_gt_d9]

theorem explicit_grh_two_scale_1473_Z4389 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 4389 ≤ X) (lo : (1473/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    Either (5*m) (localFactor (5*m)) X Y := by
  have hY := ((onset_mono (by decide : 3510 ≤ 4389)).trans hx).trans
    (lower_scale (by norm_num) lo)
  exact combine (many_five_Z3510 grh hY) (by norm_num) (by norm_num)
    range_margin_five (two_le hx) lo le_rfl
    (fun h => Scheme15Far.far_count grh hx h (by exact_mod_cast hi))

theorem explicit_grh_two_scale_1289_Z18346 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 18346 ≤ X) (lo : (1289/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    Either (9*Scheme14NineGrid.m) (localFactor (9*Scheme14NineGrid.m)) X Y := by
  have hY := hx.trans (lower_scale (by norm_num) lo)
  have hX := (onset_mono (by decide : 4389 ≤ 18346)).trans hx
  exact combine (many_nine_Z18346 grh hY) (by norm_num) (by norm_num)
    range_margin_nine (two_le hx) lo dim_comparison
    (fun h => Scheme15Far.far_count grh hX h (by exact_mod_cast hi))

private theorem isolate {a r : ℝ} {K : ℕ} (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 4389 ≤ X) (h : Many K a Y) (ap : 0 < a) (hr : 1 ≤ r)
    (margin : 1 < a*r*exp 1) (lo : r*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  rcases le_total (Y:ℝ) (2*X) with near|far
  · have xy := lower_scale hr lo
    have yp := (pow_pos (by decide : (0:ℕ)<2) _).trans_le (hx.trans xy)
    exact (h.locked yp).exclude ap margin.le xy lo near
  exact Scheme15Far.far_isolation_Z4389 grh hx (by exact_mod_cast far) (by exact_mod_cast hi)

theorem explicit_grh_isolation_1473_Z4389 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 4389 ≤ X) (lo : (1473/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have hY := ((onset_mono (by decide : 3510 ≤ 4389)).trans hx).trans
    (lower_scale (by norm_num) lo)
  exact isolate grh hx (many_five_Z3510 grh hY) (by norm_num) (by norm_num)
    range_margin_five lo hi

theorem explicit_grh_isolation_1289_Z18346 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 18346 ≤ X) (lo : (1289/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have hY := hx.trans (lower_scale (by norm_num) lo)
  exact isolate grh ((onset_mono (by decide : 4389 ≤ 18346)).trans hx)
    (many_nine_Z18346 grh hY) (by norm_num) (by norm_num) range_margin_nine lo hi

theorem explicit_grh_isolation_1473_Z4391 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    (hx : 2^tower 4391 ≤ X) (lo : (1473/1000:ℝ)*X ≤ Y) (hi : (Y:ℝ) ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  explicit_grh_isolation_1473_Z4389 grh ((onset_mono (by decide : 4389 ≤ 4391)).trans hx) lo hi

theorem explicit_grh_density_6757_Z4389 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (N : ℕ) :
    (6757/10000:ℝ)*N - ((2^(tower 4389) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1473) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ N
  intro x hx y l u
  norm_num at l u
  exact explicit_grh_isolation_1473_Z4389 grh hx (by linarith) u

theorem explicit_grh_density_7736_Z18346 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (N : ℕ) :
    (7736/10000:ℝ)*N - ((2^(tower 18346) : ℕ) : ℝ) ≤ ((excluded N).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1000/1289) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ N
  intro x hx y l u
  norm_num at l u
  exact explicit_grh_isolation_1289_Z18346 grh hx (by linarith) u

end
end Erdos287.Scheme15
