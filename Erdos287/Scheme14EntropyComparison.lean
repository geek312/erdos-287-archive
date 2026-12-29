import Erdos287.Scheme14EntropyCutoff

/-! Comparison with the threshold for excluding every multiple. -/
namespace Erdos287.Scheme14Entropy
open Finset Real Filter Asymptotics Scheme14
open private lcmUpTo_eq from Erdos287.SharedBasic
noncomputable section
set_option maxHeartbeats 800000

/-- One summand of the old threshold dominates an exponential. -/
theorem old_lower {U : ℕ} (hu : 1 ≤ U) : 2^U ≤ BThreshold (3*U) := by
  have l (n : ℕ) : 3*n+1 ≤ 2^(2*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.mul_succ,pow_add]
      omega
  have a : 2^U ≤ lcmUpTo (3*U) := by
    rw [lcmUpTo_eq]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(2*U))
    calc
      2^(2*U)*2^U = 2^(3*U) := by rw [← pow_add,show 2*U+U = 3*U by omega]
      _ ≤ (3*U+1) * Nat.lcmUpto (3*U) := Chebyshev.two_pow_le_mul_lcmUpto _
      _ ≤ _ := Nat.mul_le_mul_right _ (l U)
  have b := single_le_sum (f := fun j : ℕ => lcmUpTo (3*U)/j) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ 3*U by omega))
  rw [Nat.div_one] at b
  exact a.trans b

theorem old_log_lower {U : ℕ} (hu : 1 ≤ U) :
    U * log 2 ≤ log (BThreshold (3*U)) := by
  have h : (2:ℝ)^U ≤ BThreshold (3*U) := by exact_mod_cast old_lower hu
  rw [← log_pow]
  exact log_le_log (by positivity) h

/-- For fixed input dimension and coefficient the new log threshold
is little-oh of the logarithm of the classical exclusion threshold. -/
theorem cutoff_vs_old (K : ℕ) (c : ℝ) :
    (fun U => cutoff U K c) =o[atTop] (fun U : ℕ => log (BThreshold (3*U))) := by
  apply IsLittleO.of_bound
  intro ε hε
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop 1,(cutoff_sublinear K c).bound (mul_pos hε lp)]
    with U hu h
  rw [Real.norm_eq_abs (U:ℝ),abs_of_nonneg (Nat.cast_nonneg _)] at h
  refine h.trans ?_
  rw [mul_assoc,mul_comm (log 2),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((old_log_lower hu).trans (le_abs_self _)) hε.le

/-- Any fixed positive power of the classical threshold eventually suffices,
provided that the count of prime multiples is available at that scale. -/
theorem replacement_at_power (K : ℕ) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ U : ℕ in atTop, ∀ M : ℕ, ε * log (BThreshold (3*U)) ≤ log M →
      Witness U K c M → Pack K (c/2) M := by
  filter_upwards [eventually_ge_atTop 2,(cutoff_vs_old K c).bound he] with U hu h
  intro M hm w
  have pos := old_log_lower (show 1 ≤ U by omega)
  have a : 0 ≤ log (BThreshold (3*U)) :=
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))).trans pos
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a] at h
  exact entropy_cutoff_replacement hu hc (((le_abs_self _).trans h).trans hm) w

end
end Erdos287.Scheme14Entropy
