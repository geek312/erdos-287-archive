import Paper287.Layers
import Erdos287PrimeTheory.Vendor.RoughNormalization

/-! Asymptotic assertion of Proposition 5.5.  Mertens' second theorem is
used in the form already proved in the historical library. The error in
the count of layers costs at most the upper cutoff, so no estimate for
the prime counting function is required. -/

namespace Paper287.Layers

open Finset Real Filter Topology
noncomputable section

/-- Upper endpoint M/(C log M) of the interval of large primes. -/
def upper (C x : ℝ) := x / (C * log x)

private def primesTo (x : ℝ) : Finset ℕ := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

def band (C x : ℝ) : Finset ℕ := primesTo (upper C x) \ primesTo (√x)

theorem mem_band {C x : ℝ} (hC : 0 < C) (hx : 1 < x) {p : ℕ} :
    p ∈ band C x ↔ p.Prime ∧ √x < (p : ℝ) ∧ (p : ℝ) ≤ x / (C * log x) := by
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hu : 0 ≤ upper C x := by unfold upper; positivity
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    obtain ⟨hs,hp⟩ := mem_filter.mp ha
    refine ⟨hp, lt_of_not_ge (fun e => hb (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor e⟩,hp⟩)), ?_⟩
    exact (Nat.le_floor_iff hu).mp (mem_Ioc.mp hs).2
  · rintro ⟨hp,hl,hr⟩
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,Nat.le_floor hr⟩,hp⟩, ?_⟩
    intro h
    exact hl.not_ge ((Nat.le_floor_iff (sqrt_nonneg _)).mp (mem_Ioc.mp (mem_filter.mp h).1).2)

private theorem log_ratio {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ => log (upper C x) / log (√x)) atTop (𝓝 2) := by
  have tC := Real.tendsto_log_atTop.const_mul_atTop hC
  have t : Tendsto (fun x : ℝ => log (C * log x) / (C * log x)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tC
  have t' : Tendsto (fun x : ℝ => 2 * (1 - C * (log (C * log x) / (C * log x))))
      atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds.sub (t.const_mul C) :
      Tendsto (fun x : ℝ => 1 - C * (log (C * log x) / (C * log x)))
        atTop (𝓝 (1 - C * 0))).const_mul 2
  apply t'.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  rw [upper, Real.log_div hx'.ne' (by positivity), Real.log_sqrt hx'.le]
  field_simp

private theorem sqrt_le_upper {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, √x ≤ upper C x := by
  filter_upwards [eventually_gt_atTop 1,
    (log_ratio hC).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx hr
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hlow : 0 < log (√x) := by rw [Real.log_sqrt hx'.le]; positivity
  have hu : 0 < upper C x := by unfold upper; positivity
  apply (Real.log_le_log_iff (sqrt_pos.mpr hx') hu).mp
  simpa only [one_mul] using ((lt_div_iff₀ hlow).mp hr).le

/-- The reciprocal sum over the full moving prime band tends to log 2. -/
theorem reciprocal_limit {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ => ∑ p ∈ band C x, (1 : ℝ) / p) atTop (𝓝 (log 2)) := by
  have hu : Tendsto (upper C) atTop atTop :=
    tendsto_atTop_mono' atTop (sqrt_le_upper hC) Real.tendsto_sqrt_atTop
  have he : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have ht := ((log_ratio hC).log (by norm_num)).add
    ((he.comp hu).sub (he.comp Real.tendsto_sqrt_atTop))
  rw [sub_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [sqrt_le_upper hC, hu.eventually (eventually_gt_atTop 1),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1)] with x h h₁ h₂
  have sub : primesTo (√x) ⊆ primesTo (upper C x) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono h))
  rw [band, sum_sdiff_eq_sub sub, primesTo, primesTo, Mertens.sum_prime_div_eq,
    Mertens.sum_prime_div_eq]
  simp only [Function.comp_apply, Real.log_div (Real.log_pos h₁).ne' (Real.log_pos h₂).ne']
  ring

/-- Proportion of I covered by multiples of the primes in the band. -/
def coveredProportion (C ρ : ℝ) (M : ℕ) : ℝ :=
  let I := Ioc ⌊(M : ℝ) / ρ⌋₊ M
  (((band C M).biUnion (sites I)).card : ℝ) / I.card

private theorem proportion_error {C ρ : ℝ} (hC : 0 < C) (hρ : 1 < ρ)
    {M : ℕ} (hM : 1 < (M : ℝ)) :
    |coveredProportion C ρ M - ∑ p ∈ band C M, (1 : ℝ) / p| ≤
      1 / (((1 - 1 / ρ) * C) * log M) := by
  let L := ⌊(M : ℝ) / ρ⌋₊
  have hM' := zero_lt_one.trans hM
  have hρ' := zero_lt_one.trans hρ
  have hlog := Real.log_pos hM
  have hpos : 0 < 1 - 1 / ρ := sub_pos.mpr ((div_lt_one hρ').mpr hρ)
  have hL : (L : ℝ) ≤ M / ρ := Nat.floor_le (by positivity)
  have hgap : (1 - 1 / ρ) * M ≤ (M : ℝ) - L := by
    rw [sub_mul, one_mul, mul_comm (1 / ρ), mul_one_div]
    exact sub_le_sub_left hL _
  have hD := (mul_pos hpos hM').trans_le hgap
  have hLM : L ≤ M := Nat.cast_le (α := ℝ) |>.mp (sub_pos.mp hD).le
  have hP : ∀ p ∈ band C M, p.Prime ∧ M < p * p := by
    intro p hp
    obtain ⟨pr,l,_⟩ := (mem_band hC hM).mp hp
    have h := (Real.sqrt_lt' (by exact_mod_cast pr.pos : 0 < (p : ℝ))).mp l
    rw [sq] at h
    exact ⟨pr, by exact_mod_cast h⟩
  have hcard : ((band C M).card : ℝ) ≤ (M : ℝ) / (C * log M) := by
    have hsub : band C M ⊆ Ioc 0 ⌊(M : ℝ) / (C * log M)⌋₊ :=
      fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact Nat.cast_le.mpr h |>.trans (Nat.floor_le (by positivity))
  change |(((band C M).biUnion (sites (Ioc L M))).card : ℝ) /
    ((Ioc L M).card : ℝ) - _| ≤ _
  rw [Nat.card_Ioc, Nat.cast_sub hLM, div_sub' hD.ne', abs_div, abs_of_pos hD]
  apply (div_le_div_of_nonneg_right ((coverage_error hLM _ hP).trans hcard) hD.le).trans
  apply (div_le_div_of_nonneg_left (by positivity) (mul_pos hpos hM') hgap).trans
  apply le_of_eq
  field_simp

/-- Proposition 5.5. The disjoint prime layers cover a proportion log 2 + o(1)
of the integer interval (⌊M/ρ⌋, M], for every fixed ρ > 1 and C > 0. -/
theorem coveredProportion_tendsto {C ρ : ℝ} (hC : 0 < C) (hρ : 1 < ρ) :
    Tendsto (coveredProportion C ρ) atTop (𝓝 (log 2)) := by
  have hρ' := zero_lt_one.trans hρ
  have hpos := mul_pos (sub_pos.mpr ((div_lt_one hρ').mpr hρ)) hC
  have hM : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun M : ℕ => ∑ p ∈ band C M, (1 : ℝ) / p) atTop (𝓝 (log 2)) :=
    (reciprocal_limit hC).comp hM
  have ht := ((Real.tendsto_log_atTop.comp hM).const_mul_atTop hpos).const_div_atTop 1
  have herr : Tendsto (fun M : ℕ => coveredProportion C ρ M -
      ∑ p ∈ band C M, (1 : ℝ) / p) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hM.eventually (eventually_gt_atTop 1)] with M h
    rw [Real.norm_eq_abs]
    exact proportion_error hC hρ h
  simpa only [sub_add_cancel, zero_add] using herr.add hr

end
end Paper287.Layers
