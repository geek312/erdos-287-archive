import Paper287.LayerDensity

/-! Removing all sites divisible by a prime above the upper endpoint of
the large-prime band costs only a zero-density exceptional set. -/

namespace Paper287.LargeTail

open Finset Real Filter Topology Paper287.Layers
noncomputable section

/-- A prime divisor above the upper cutoff of Proposition 5.5. -/
def Tail (C : ℝ) (M n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Layers.upper C M < (p : ℝ)

private def primesTo (x : ℝ) : Finset ℕ := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

private def tailPrimes (C x : ℝ) : Finset ℕ := primesTo x \ primesTo (Layers.upper C x)

private theorem log_ratio {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ => log (Layers.upper C x) / log x) atTop (𝓝 1) := by
  have tC := Real.tendsto_log_atTop.const_mul_atTop hC
  have t : Tendsto (fun x : ℝ => log (C * log x) / (C * log x)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tC
  have t' : Tendsto (fun x : ℝ => 1 - C * (log (C * log x) / (C * log x)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (t.const_mul C) :
      Tendsto (fun x : ℝ => 1 - C * (log (C * log x) / (C * log x)))
        atTop (𝓝 (1 - C * 0)))
  apply t'.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  rw [Layers.upper, Real.log_div hx'.ne' (by positivity)]
  field_simp

private theorem reciprocal_limit {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ => ∑ p ∈ tailPrimes C x, (1 : ℝ) / p) atTop (𝓝 0) := by
  have hs : ∀ᶠ x : ℝ in atTop, √x ≤ Layers.upper C x := by
    filter_upwards [eventually_gt_atTop 1,
      (log_ratio hC).eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1))] with x hx hr
    have hx' := zero_lt_one.trans hx
    have hlog := Real.log_pos hx
    have hu : 0 < Layers.upper C x := by unfold Layers.upper; positivity
    apply (Real.log_le_log_iff (sqrt_pos.mpr hx') hu).mp
    rw [Real.log_sqrt hx'.le]
    linarith [(lt_div_iff₀ hlog).mp hr]
  have hu : Tendsto (Layers.upper C) atTop atTop :=
    tendsto_atTop_mono' atTop hs Real.tendsto_sqrt_atTop
  have he : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have ht := ((he.sub (he.comp hu)).sub ((log_ratio hC).log (by norm_num)))
  rw [Real.log_one, sub_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1, hu.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.const_mul_atTop hC).eventually (eventually_ge_atTop 1)]
    with x hx h₁ h₂
  have le : Layers.upper C x ≤ x := div_le_self (zero_lt_one.trans hx).le h₂
  have sub : primesTo (Layers.upper C x) ⊆ primesTo x :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono le))
  rw [tailPrimes, sum_sdiff_eq_sub sub, primesTo, primesTo, Mertens.sum_prime_div_eq,
    Mertens.sum_prime_div_eq]
  simp only [Function.comp_apply, Real.log_div (Real.log_pos h₁).ne' (Real.log_pos hx).ne']
  ring

/-- Any set of positive sites at most M, each with a prime divisor
above M/(C log M), has cardinality o(M). -/
theorem sparse {C : ℝ} (hC : 0 < C) (E : ℕ → Finset ℕ)
    (h : ∀ᶠ M in atTop, ∀ n ∈ E M, n ∈ Ioc 0 M ∧ Tail C M n) :
    Tendsto (fun M => ((E M).card : ℝ) / M) atTop (𝓝 0) := by
  have hm : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    ((reciprocal_limit hC).comp hm)
  filter_upwards [h, hm.eventually (eventually_gt_atTop 1)] with M hE hM
  have hM' := zero_lt_one.trans hM
  have hlog := Real.log_pos hM
  have hu : 0 ≤ Layers.upper C M := by unfold Layers.upper; positivity
  have hsub : E M ⊆ (tailPrimes C M).biUnion (sites (Ioc 0 M)) := by
    intro n hn
    obtain ⟨hI, p, hp, hd, htail⟩ := hE n hn
    have hpM := (Nat.le_of_dvd (mem_Ioc.mp hI).1 hd).trans (mem_Ioc.mp hI).2
    refine mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨hI, hd⟩⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor (by exact_mod_cast hpM)⟩, hp⟩
    · intro hg
      exact htail.not_ge ((Nat.le_floor_iff hu).mp (mem_Ioc.mp (mem_filter.mp hg).1).2)
  change ((E M).card : ℝ) / M ≤ ∑ p ∈ tailPrimes C M, (1 : ℝ) / p
  rw [div_le_iff₀ hM', sum_mul]
  have hc := (card_le_card hsub).trans card_biUnion_le
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro p hp
  have hpr : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
  rw [card_sites 0 M hpr.pos, Nat.zero_div, Nat.sub_zero,
    mul_comm, mul_one_div, le_div_iff₀ (by exact_mod_cast hpr.pos : 0 < (p : ℝ))]
  exact_mod_cast Nat.div_mul_le_self M p

end
end Paper287.LargeTail
