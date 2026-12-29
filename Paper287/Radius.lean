import Paper287.SmoothHit
import Paper287.Transfer
import Paper287.MajorArc

/-! Choosing the Fourier cutoff using only the width of the reservoir. -/

namespace Paper287.Radius
open Finset Real Filter Topology Paper287.SmoothHit Paper287.MajorArc
noncomputable section

private theorem card_bound {M : ℕ} {ρ : ℝ} (hρ : 1 < ρ) (hM : 0 < (M : ℝ))
    {R : Finset ℕ} (hR : R ⊆ Ioc (Rounded.lower ρ M) M)
    (hw : ρ^2 ≤ (M : ℝ)*(Layers.mass R : ℝ)^2) : (M : ℝ) ≤ (R.card : ℝ)^2 := by
  have hr := zero_lt_one.trans hρ
  have hb : (Layers.mass R : ℝ) ≤ R.card * (ρ / M) := by
    unfold Layers.mass
    rw [Rat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hn
    have lo := (mem_Ioc.mp (hR hn)).1
    have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h : (M : ℝ) / ρ < n := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast (show ⌊(M : ℝ) / ρ⌋₊ + 1 ≤ n from lo))
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,div_le_div_iff₀ npos hM,one_mul,mul_comm ρ]
    exact ((div_lt_iff₀ hr).mp h).le
  have hn : 0 ≤ (Layers.mass R : ℝ) := by unfold Layers.mass; positivity
  have ha := hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb 2) hM.le)
  field_simp at ha
  linarith

private theorem log_small (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, (4 * (K * log x)^3)^4 ≤ x := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((12 : ℕ) : ℝ) (zero_lt_one : (0:ℝ) < 1)
    ).tendsto_div_nhds_zero).const_mul (4^4 * K^12)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with x hx hx'
  simp only [Real.rpow_natCast,Real.rpow_one] at hx
  rw [← mul_div_assoc, div_lt_iff₀ hx', one_mul] at hx
  linarith

private theorem radius_bound {ρ M N L : ℝ} (hρ : 1 < ρ)
    (hm : 0 < M) (hL : 1 ≤ L) (hlo : M ≤ (L + 1) * ρ)
    (hc : M ≤ N^2) (hn : 0 ≤ N) (hl : 1 ≤ log M)
    (hs : (4 * (2 * π * ρ * log M)^3)^4 ≤ M) :
    let H := M * log M / √N
    let θ := 2 * π * H / (L + 1)
    0 ≤ H ∧ 2*H ≤ L ∧ θ ≤ 1 ∧ 4*N*θ^3 ≤ 1 := by
  intro H θ
  have hN : 0 < N := lt_of_le_of_ne hn (by intro e; rw [← e] at hc; nlinarith)
  have hr := zero_lt_one.trans hρ
  have hlog := zero_lt_one.trans_le hl
  have hsqrt := Real.sqrt_pos.mpr hN
  have hL' := zero_lt_one.trans_le hL
  let A := 2 * π * ρ * log M
  have ha : 1 ≤ A := by
    unfold A
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hρ.le) hl
  have he : 4 * A^3 ≤ √N := by
    apply Real.le_sqrt_of_sq_le
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hn
    rw [← pow_mul]
    exact hs.trans hc
  have ht : θ ≤ A / √N := by
    unfold θ H A
    field_simp
    linarith
  have hp : A / √N ≤ 1/4 := by
    rw [div_le_iff₀ hsqrt]
    linarith [pow_le_pow_right₀ ha (by decide : 1 ≤ 3)]
  have hH : 0 ≤ H := by unfold H; positivity
  have ht' := ht.trans hp
  refine ⟨hH, ?_, by linarith, ?_⟩
  · unfold θ at ht'
    have h := (div_le_iff₀ (by positivity : 0 < L + 1)).mp ht'
    nlinarith [Real.pi_gt_three]
  · have ht₀ : 0 ≤ θ := by unfold θ; positivity
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht 3)
      (by positivity : 0 ≤ 4*N)).trans
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (√N)^3), one_mul,
      pow_succ (√N) 2, Real.sq_sqrt hn]
    linarith only [mul_le_mul_of_nonneg_left he hn]

private theorem tail_bound {L M Q : ℕ} {R : Finset ℕ} {κ : ℝ}
    (hM : 4 ≤ (M : ℝ)) (hle : (L : ℝ) ≤ M) (hQ : (M : ℝ) < Q)
    (hR : 0 < (R.card : ℝ)) (hκ : 2 ≤ 8 * κ * log M) :
    tailBudget L M Q R κ (M * log M / √(R.card : ℝ)) < 1 := by
  have hm : 0 < (M : ℝ) := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ (M : ℝ))
  have eq : (R.card : ℝ) * (M * log M / √(R.card : ℝ) / M)^2 = (log M)^2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hR.le, mul_pow]
    field_simp
  have hex : exp (-8 * κ * (log M)^2) ≤ 1 / (M : ℝ)^2 := by
    have h : exp (-(log M + log M)) = 1 / (M : ℝ)^2 := by
      rw [exp_neg,exp_add,exp_log hm,sq,one_div]
    rw [← h,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hκ hl]
  unfold tailBudget
  rw [eq]
  have hh := mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ (L : ℝ) + 1)
  have hi : ((L : ℝ) + 1) * (1 / (M : ℝ)^2) ≤ 1/2 := by
    field_simp
    nlinarith
  have hj : 1 / (Q : ℝ) < 1/2 := by
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

private theorem floor_bound {ρ : ℝ} (hρ : 1 < ρ) {M : ℕ} (hm : ρ ≤ M) :
    let L := Rounded.lower ρ M
    1 ≤ (L : ℝ) ∧ (L : ℝ) ≤ M ∧ (M : ℝ) ≤ ((L : ℝ)+1) * ρ ∧
    ((1 + exp (ρ * log 3))⁻¹)^2 ≤ varianceFloor L M := by
  intro L
  have hr := zero_lt_one.trans hρ
  have hlo : (M : ℝ) ≤ ((L : ℝ)+1)*ρ := ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)).le
  have hi : (L : ℝ) ≤ M := (Nat.floor_le (by positivity : (0:ℝ) ≤ M / ρ)).trans
    (div_le_self (by positivity) hρ.le)
  have h1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hr).mpr hm)
  refine ⟨by exact_mod_cast h1,hi,hlo,?_⟩
  unfold varianceFloor
  apply pow_le_pow_left₀ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply add_le_add_right
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ (by positivity : 0 < (L : ℝ)+1)]
  linarith only [mul_le_mul_of_nonneg_right hlo (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))]

/-- Variance floor uniform over the entire interval and all bounded tilts. -/
def floorValue (ρ : ℝ) := ((1 + exp (ρ * log 3))⁻¹)^2

/-- A wide reservoir permits a common positive variance floor and Fourier
radii satisfying every numerical condition of the major arc estimate. The
only further hypothesis in `MajorArc.quantitative` is the high arc energy. -/
theorem at_floor {ρ : ℝ} (hρ : 1 < ρ) (R : ℕ → Finset ℕ)
    (hR : ∀ᶠ M in atTop, R M ⊆ Ioc (Rounded.lower ρ M) M)
    (wide : Tendsto (fun M : ℕ => (M:ℝ)*(Layers.mass (R M):ℝ)^2) atTop atTop) :
    0 < floorValue ρ ∧ ∀ᶠ M in atTop, ∃ H : ℝ,
      floorValue ρ ≤ varianceFloor (Rounded.lower ρ M) M ∧ 0 ≤ H ∧
      2*H ≤ Rounded.lower ρ M ∧ 2*H+1 < Rounded.oddLcm (Rounded.paperY M) ∧
      radius (Rounded.lower ρ M) H ≤ 1 ∧
      4 * ((R M).card : ℝ) * (radius (Rounded.lower ρ M) H)^3 ≤ 1 ∧
      tailBudget (Rounded.lower ρ M) M (Rounded.oddLcm (Rounded.paperY M)) (R M) (floorValue ρ) H < 1 := by
  let κ := ((1 + exp (ρ * log 3))⁻¹)^2
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨hk,?_⟩
  have hm : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hm
  filter_upwards [hR, wide.eventually (eventually_ge_atTop (ρ^2)),
    hm.eventually (eventually_ge_atTop ρ), hm.eventually (eventually_ge_atTop 4),
    hlog.eventually (eventually_ge_atTop 1),
    (hlog.const_mul_atTop (show 0 < 8 * κ by positivity)).eventually (eventually_ge_atTop 2),
    hm.eventually (log_small (2 * π * ρ)),
    Rounded.paper_grid.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with M hsub hw hρM hM hl hκ hs hg
  have hp : 0 < (M : ℝ) := by linarith
  have hc := card_bound hρ hp hsub hw
  have hn : 0 < ((R M).card : ℝ) := lt_of_le_of_ne (by positivity)
    (by intro e; rw [← e] at hc; nlinarith)
  have hq : 0 < (Rounded.oddLcm (Rounded.paperY M) : ℝ) :=
    Nat.cast_pos.mpr (Rounded.oddLcm_valid _).1
  have hq' := (div_lt_iff₀ hq).mp hg
  obtain ⟨h1,hi,hlo,hfloor⟩ := floor_bound hρ hρM
  obtain ⟨hH,hsz,ht,hcube⟩ := radius_bound hρ hp h1 hlo hc hn.le hl hs
  refine ⟨M * log M / √((R M).card : ℝ), hfloor, hH, hsz, ?_, ht, hcube, ?_⟩
  · linarith
  · exact tail_bound hM hi (by linarith) hn hκ

/-- Existence formulation when the explicit variance floor is immaterial. -/
theorem eventual {ρ : ℝ} (hρ : 1 < ρ) (R : ℕ → Finset ℕ)
    (hR : ∀ᶠ M in atTop, R M ⊆ Ioc (Rounded.lower ρ M) M)
    (wide : Tendsto (fun M : ℕ => (M:ℝ)*(Layers.mass (R M):ℝ)^2) atTop atTop) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ M in atTop, ∃ H : ℝ,
      κ ≤ varianceFloor (Rounded.lower ρ M) M ∧ 0 ≤ H ∧
      2*H ≤ Rounded.lower ρ M ∧ 2*H+1 < Rounded.oddLcm (Rounded.paperY M) ∧
      radius (Rounded.lower ρ M) H ≤ 1 ∧
      4 * ((R M).card : ℝ) * (radius (Rounded.lower ρ M) H)^3 ≤ 1 ∧
      tailBudget (Rounded.lower ρ M) M (Rounded.oddLcm (Rounded.paperY M)) (R M) κ H < 1 :=
  ⟨floorValue ρ, at_floor hρ R hR wide⟩

end
end Paper287.Radius
