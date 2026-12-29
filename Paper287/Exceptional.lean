import Paper287.Layers
import Paper287.Walls

/-! The vanishing-density consequence of Lemma 5.1.  Every exceptional
prime power contains a large square divisor, so the harmonic telescoping
estimate from §2 suffices here. -/

namespace Paper287.Exceptional

open Finset Filter Topology Paper287.Layers

def Power (M n : ℕ) : Prop :=
  ∃ p g : ℕ, p.Prime ∧ 2 ≤ g ∧ p^g ∣ n ∧ M^11 < p^(12*g+6)

variable {M n K : ℕ}

/-- The worst exponent in this reduction is the cube, where 42 = 12·3 + 6. -/
theorem large_square (hn : n ∈ Ioc 0 M) (hp : Power M n) :
    ∃ d : ℕ, d ≤ M ∧ d^2 ∣ n ∧ M^11 < d^42 := by
  obtain ⟨p,g,hpr,hg,hd,hgt⟩ := hp
  obtain ⟨hpos,hmax⟩ := mem_Ioc.mp hn
  refine ⟨p^(g/2),?_,?_,?_⟩
  · exact (Nat.le_of_dvd hpos ((Nat.pow_dvd_pow p (show g/2 ≤ g by omega)).trans hd)).trans hmax
  · rw [← pow_mul]
    exact (Nat.pow_dvd_pow p (by omega)).trans hd
  · rw [← pow_mul]
    exact hgt.trans_le (Nat.pow_le_pow_right hpr.pos (by omega))

private theorem square_tail (hk : 0 < K) (hkm : K ≤ M) :
    (∑ d ∈ Ioc K M, (1 : ℝ) / (d : ℝ)^2) ≤ 1 / (K : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Paper287.correction_bound hk hkm ∅)
  rw [Finset.sdiff_empty] at h
  push_cast at h
  apply le_trans _ (h.trans (sub_le_self _ (by positivity)))
  refine Finset.sum_le_sum fun d hd => ?_
  have h1 : 1 < (d : ℝ) := by exact_mod_cast (show 1 ≤ K from hk).trans_lt (mem_Ioc.mp hd).1
  apply one_div_le_one_div_of_le (mul_pos (by positivity) (sub_pos.mpr h1))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)

/-- An explicit density bound valid for every admissible cutoff K. -/
theorem density_bound (E : Finset ℕ) (h : ∀ n ∈ E, n ∈ Ioc 0 M ∧ Power M n)
    (hk : 0 < K) (hkm : K ≤ M) (hpow : K^42 ≤ M^11) :
    (E.card : ℝ) / M ≤ 1 / (K : ℝ) := by
  let P (d : ℕ) := sites (Ioc 0 M) (d^2)
  have sub : E ⊆ (Ioc K M).biUnion P := by
    intro n hn
    obtain ⟨hi,hp⟩ := h n hn
    obtain ⟨d,hmax,hd,hl⟩ := large_square hi hp
    have hdK : K < d := by
      by_contra! he
      exact hl.not_ge ((Nat.pow_le_pow_left he 42).trans hpow)
    exact mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨hdK,hmax⟩,mem_filter.mpr ⟨hi,hd⟩⟩
  have hc : E.card ≤ ∑ d ∈ Ioc K M, (P d).card :=
    (card_le_card sub).trans (card_biUnion_le)
  have hm0 : 0 < (M : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkm)
  rw [div_le_iff₀' hm0]
  calc
    _ ≤ ((∑ d ∈ Ioc K M, (P d).card : ℕ) : ℝ) := Nat.cast_le.mpr hc
    _ ≤ (M : ℝ) * ∑ d ∈ Ioc K M, (1 : ℝ) / (d : ℝ)^2 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 := hk.trans (mem_Ioc.mp hd).1
      rw [show P d = sites (Ioc 0 M) (d^2) from rfl, card_sites _ _ (by positivity),
        Nat.zero_div, Nat.sub_zero, mul_one_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M (d^2)
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_tail hk hkm) hm0.le

theorem sparse (E : ℕ → Finset ℕ)
    (h : ∀ᶠ M in atTop, ∀ n ∈ E M, n ∈ Ioc 0 M ∧ Power M n) :
    Tendsto (fun M => ((E M).card : ℝ) / M) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / ε)
  have hk : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  filter_upwards [h, eventually_ge_atTop K, eventually_ge_atTop (K^42)] with M hE hkm hpow
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine (density_bound _ hE hk hkm (hpow.trans ?_)).trans_lt ?_
  · simpa using Nat.pow_le_pow_right (hk.trans_le hkm) (show 1 ≤ 11 by decide)
  · rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hε).mp hK

end Paper287.Exceptional
