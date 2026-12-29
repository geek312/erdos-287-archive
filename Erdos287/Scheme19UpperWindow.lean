import Erdos287.Scheme19UpperRadix
namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}

open private lcmUpTo_eq from Erdos287.SharedBasic

def gapLcm (m D : ℕ) := (grid m).lcm fun z => blockGap m D z.1 z.2

theorem ap_spacing_estimate {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, log (spacing m) ≤ (1+δ)*(m:ℝ)^2 := by
  obtain ⟨C,bd⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have t : Tendsto (fun m : ℕ => m^2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n) tendsto_id
  filter_upwards [t.eventually (Scheme10Mass.theta_error (half_pos dp)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*C/δ)] with m h u
  rw [spacing,lcmUpTo_eq,←Chebyshev.psi_eq_log_lcmUpto]
  have a := bd ((m^2:ℕ):ℝ)
  rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] at a
  rw [Nat.cast_pow] at h ⊢
  linarith only [a,(abs_le.mp h).2,mul_le_mul_of_nonneg_right
    ((div_le_iff₀ dp).mp u) (Nat.cast_nonneg (α:=ℝ) m)]

theorem ap_spacing_transfer {x : ℕ} (hm : 0 < m) (d : D ≤ 2*m^2)
    (h : x ≤ gapProduct m D) :
    log ((x+largestGap m D:ℕ):ℝ) ≤
      log 2 + (m:ℝ)^2*(log (spacing m) + log 4 + 2*log m) := by
  have tp := ap_spacing_pos m
  have v : 1 ≤ spacing m*m^2 := Nat.mul_pos tp (Nat.one_le_pow _ _ hm)
  have bd : largestGap m D ≤ spacing m*4*m^2 := calc
    _ ≤ spacing m*m^2+spacing m*(2*m^2+m^2) :=
      Nat.add_le_add v (Nat.mul_le_mul_left _ (Nat.add_le_add_right d _))
    _ = spacing m*4*m^2 := by ring
  have t := ap_gap_prod_bound m D
  have u := Nat.le_self_pow (show m^2 ≠ 0 by positivity) (largestGap m D)
  have ub : x + largestGap m D ≤ 2*(spacing m*4*m^2)^(m^2) := by
    have q := Nat.pow_le_pow_left bd (m^2)
    omega
  have p : 0 < x + largestGap m D := by unfold largestGap; omega
  have w := log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr ub)
  push_cast at w ⊢
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at w
  push_cast at w
  exact w

theorem ap_spacing_upper {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ D ≤ 2*m^2, ∀ x ≤ gapProduct m D,
      log ((x+largestGap m D:ℕ):ℝ) ≤ (1+ε)*(m:ℝ)^4 := by
  filter_upwards [eventually_gt_atTop 0,ap_spacing_estimate (half_pos ep),
    ap_quartic_limit (half_pos ep)] with m hm h t D d x u
  apply (ap_spacing_transfer hm d u).trans
  unfold ceilingLog at t
  linarith only [t,mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ))]

/-- An explicit family with comparable gaps and quartic logarithmic
cross-gap lcm. The individual height remains between cubic and quartic. -/
theorem ap_window_order {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ D ≤ 2*m^2, ∃ x : ℕ,
      let y := secondStart m D x
      let A := spacing m
      let B := m*A
      let Z := x+largestGap m D
      0 < x ∧ x < y ∧ 0 < A ∧ 0 < B ∧ Z = y+B*(m-1) ∧
      (∀ i < m, ∀ j < m, x+A*i < y+B*j ∧ y+B*j ≤ Z ∧
        y+B*j-(x+A*i) = blockGap m D i j ∧ y+B*j-(x+A*i) ∣ x+A*i) ∧
      log ((y-x:ℕ):ℝ) + (1/2-ε)*(m:ℝ)^4 ≤ log (gapLcm m D) ∧
      log (gapLcm m D) ≤ (1+ε)*(m:ℝ)^4 ∧
      (1/2-ε)*(m:ℝ)^3 ≤ log Z ∧ log Z ≤ (1+ε)*(m:ℝ)^4 := by
  filter_upwards [eventually_gt_atTop 0,ap_spacing_upper ep,ap_radix_lcm ep,
    ap_radix_both_sites ep] with m hm ub lcm sites D d
  obtain ⟨x,xp,xu,ap,bp,xy,eq,_,h⟩ := ap_upper_explicit hm d
  refine ⟨x,?_⟩
  dsimp only
  have lp : 0 < gapLcm m D := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun i _ => by unfold blockGap;omega))
  have g : gapLcm m D ≤ gapProduct m D := Nat.le_of_dvd
    (prod_pos fun _ _ => by unfold blockGap;omega) (lcm_dvd_prod _ _)
  have edges := fun i hi j hj => And.intro (h i hi j hj).1 (h i hi j hj).2.2.2
  refine ⟨xp,xy,ap,bp,eq,h,lcm _ _ _ _ _ xy ap bp rfl lp edges ?_,?_,?_,ub D d x xu⟩
  · intro i hi j hj
    rw [(h i hi j hj).2.2.1]
    exact dvd_lcm (s:=grid m) (f:=fun z => blockGap m D z.1 z.2)
      (b:=(i,j)) (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩)
  · apply le_trans _ (ub D d _ g)
    exact log_le_log (by positivity) (by gcongr;omega)
  have left := fun i hi => (h i hi 0 hm).1.le.trans (h i hi 0 hm).2.1
  have right := fun j hj => (h 0 hm j hj).2.1
  exact (sites _ _ _ _ _ _ xp xy ap bp rfl edges left right).2

end
end Erdos287.Scheme19Upper
