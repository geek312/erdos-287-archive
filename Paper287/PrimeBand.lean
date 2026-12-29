import Paper287.LayerDensity
import Paper287.Rounded

/-! Mertens' theorem on the band skipped by the odd smooth reservoir. -/

namespace Paper287.PrimeBand

open Filter Finset Topology Real Paper287.Rounded
noncomputable section

def cut (M : ℕ) : ℝ :=
  exp (3 * log M * log (log (log M)) / log (log M))

theorem grows : Tendsto cut atTop atTop := by
  have tx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have tl := Real.tendsto_log_atTop.comp tx
  have tz := Real.tendsto_log_atTop.comp tl
  apply Real.tendsto_exp_atTop.comp
    (show Tendsto (fun M : ℕ => 3 * log M * log (log (log M)) / log (log M)) atTop atTop from ?_)
  refine tendsto_atTop_mono' atTop ?_ tz
  filter_upwards [tl.eventually (eventually_gt_atTop 0),tz.eventually (eventually_gt_atTop 0),
    tx.eventually (eventually_gt_atTop 0)] with M hl hz hx
  change 0 < log (log M) at hl
  change 0 < log (log (log M)) at hz
  change 0 < log M at hx
  rw [le_div_iff₀ hl,mul_comm _ (log (log M))]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hx]) hz.le

theorem cutoff_large : ∀ᶠ M : ℕ in atTop, 2 ≤ paperY M := by
  filter_upwards [grows.eventually (eventually_ge_atTop 2)] with M h
  exact Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ cut M by simpa using h)

theorem ratio :
    Tendsto (fun M : ℕ => log (√(M : ℝ)) / log (cut M)) atTop atTop := by
  have tx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have tl := Real.tendsto_log_atTop.comp tx
  have h : Tendsto (fun M : ℕ => log (log (log M)) / log (log M)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tl
  have h' : Tendsto (fun M : ℕ => 6 * (log (log (log M)) / log (log M))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using h.const_mul 6
    filter_upwards [tl.eventually (eventually_gt_atTop 1)] with M hl
    change 1 < log (log M) at hl
    exact mul_pos (by norm_num) (div_pos (log_pos hl) (zero_lt_one.trans hl))
  apply h'.inv_tendsto_nhdsGT_zero.congr'
  filter_upwards [tx.eventually (eventually_gt_atTop 0)] with M hx
  change 0 < log M at hx
  rw [Pi.inv_apply,Real.log_sqrt (Nat.cast_nonneg _),cut, Real.log_exp]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  ring

private theorem floor_sqrt (M : ℕ) : Nat.sqrt M = ⌊√(M : ℝ)⌋₊ := by
  apply eq_of_forall_le_iff
  intro k
  rw [Nat.le_sqrt, Nat.le_floor_iff (by positivity), Real.le_sqrt (by positivity) (by positivity),sq]
  norm_cast

theorem diverges :
    Tendsto (fun M : ℕ => ∑ p ∈ (Ioc (paperY M) (Nat.sqrt M)).filter Nat.Prime,
      (p : ℝ)⁻¹) atTop atTop := by
  have he : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (Real.tendsto_log_atTop.comp ratio).atTop_add ((he.comp hs).sub (he.comp grows))
  apply ht.congr'
  filter_upwards [paperY_bounds,hs.eventually (eventually_gt_atTop 1),
    grows.eventually (eventually_gt_atTop 1)] with M hm h₁ h₂
  change 1 < √(M : ℝ) at h₁
  have le : paperY M ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using hm.1)
  let P := fun n => (Ioc 0 n).filter Nat.Prime
  have sub : P (paperY M) ⊆ P (Nat.sqrt M) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right le)
  have eq : (Ioc (paperY M) (Nat.sqrt M)).filter Nat.Prime =
      P (Nat.sqrt M) \ P (paperY M) := by
    ext p
    simp only [P,mem_filter,mem_Ioc]
    grind
  rw [eq]
  simp only [← one_div]
  rw [sum_sdiff_eq_sub sub,floor_sqrt]
  change _ = (∑ p ∈ Ioc 0 ⌊√(M : ℝ)⌋₊ with p.Prime, (1:ℝ)/p) -
    (∑ p ∈ Ioc 0 ⌊cut M⌋₊ with p.Prime, (1:ℝ)/p)
  rw [Mertens.sum_prime_div_eq,Mertens.sum_prime_div_eq]
  simp only [Function.comp_apply,Real.log_div (Real.log_pos h₁).ne' (Real.log_pos h₂).ne']
  ring

end
end Paper287.PrimeBand
