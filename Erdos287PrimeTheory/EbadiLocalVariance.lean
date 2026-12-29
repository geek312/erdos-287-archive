import Erdos287PrimeTheory.EbadiLocalProjection
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open private twin_le_one from Erdos287PrimeTheory.ShiftedExceptionalSet

/-- Only the short family of minor-arc coefficients is assumed small.
The lower bound on the major arcs is supplied by the existing Lean proof. -/
def ShortVariance (φ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → φ+ε<1 → ∀ A : ℝ, 0 < A → ∃ B : ℕ, 0 < B ∧
    ∀ᶠ N : ℕ in atTop, let H := length N (φ+ε)
    (∑ h ∈ (Icc 1 H).filter (Odd : ℕ → Prop),
      ‖(W_shift N h:ℂ)-MajorArcMainTerm N (majorArcs N B) h‖^2) ≤
      H/(log N)^A * ((N:ℝ)/4)^2

theorem supply_of_variance {φ : ℝ} (v : ShortVariance φ) :
    ShortShiftPrimePairSupply φ := by
  intro ε ep b A ap
  obtain ⟨B,p,u⟩ := v ε ep b A ap
  have s := (tendsto_rpow_atTop (show 0 < 1-(φ+ε) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [u, eventually_majorArc_lower B p, eventually_ge_atTop 2,
    s.eventually_ge_atTop 4] with N minor main n₂ t
  let H := length N (φ+ε)
  let F := fun h : ℕ => (W_shift N h:ℂ)-MajorArcMainTerm N (majorArcs N B) h
  have n : 1 < (N:ℝ) := by exact_mod_cast n₂
  have np : 0 < (N:ℝ) := zero_lt_one.trans n
  have lp := log_pos n
  have cap : (H:ℝ) ≤ N/4 := by
    have a := mul_le_mul_of_nonneg_right (show 4 ≤ (N:ℝ)^(1-(φ+ε)) from t)
      (rpow_nonneg np.le (φ+ε))
    rw [←rpow_add np,sub_add_cancel,rpow_one] at a
    exact (Nat.floor_le (by positivity)).trans (by linarith)
  have bound : ∀ h ∈ bad N H, ((N:ℝ)/4)^2 ≤ ‖F h‖^2 := by
    intro h hh
    obtain ⟨i,o,c⟩ := mem_filter.mp hh
    have center : |((h:ℤ):ℝ)| ≤ (N:ℝ)/4 := by
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.cast_le.mpr (mem_Icc.mp i).2).trans cap
    have m := main h (by exact_mod_cast o) center
    unfold target at c
    rw [lt_div_iff₀ (by positivity)] at c
    have cc := mul_le_mul_of_nonneg_right twin_le_one np.le
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    refine le_trans ?_ (neg_le_abs _)
    simp only [F,Complex.sub_re,Complex.ofReal_re]
    linarith only [c,m,cc,W_shift_le_pairCount n₂ h,np]
  apply pairs_of_bad
  apply le_of_mul_le_mul_right _ (show 0 < ((N:ℝ)/4)^2 by positivity)
  calc
    _ = ∑ _h ∈ bad N H, ((N:ℝ)/4)^2 := by simp [H]
    _ ≤ ∑ h ∈ bad N H, ‖F h‖^2 := sum_le_sum bound
    _ ≤ ∑ h ∈ (Icc 1 H).filter (Odd : ℕ → Prop), ‖F h‖^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro h hh
      obtain ⟨i,o,_⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨i,o⟩
    _ ≤ _ := minor

end
end Erdos287PrimeTheory.EbadiLocal

