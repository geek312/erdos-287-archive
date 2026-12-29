import Erdos287PrimeTheory.Distribution
import Erdos287PrimeTheory.ConditionalGlobal

/-! Quantitative meaning of a uniform strict twist margin. -/

open Filter Finset
open scoped Topology Classical

namespace Erdos287PrimeTheory
noncomputable section

def primePairSet (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (N/2) N).filter fun q => q.Prime ∧ (2*q-1).Prime

theorem primePairWeight_eq_sum (N : ℕ) : primePairWeight N =
    ∑ q ∈ primePairSet N, Real.log q * Real.log (2*q-1 : ℕ) := by
  have he : (squarefreeBand N).filter (fun q => (2*q-1).Prime) = primePairSet N := by
    ext q
    simp only [squarefreeBand,primePairSet,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨_,hN⟩,hq⟩,hb,_⟩,hp⟩
      have := hq.two_le
      exact ⟨⟨by omega,hN⟩,hq,hp⟩
    · rintro ⟨⟨hlo,hhi⟩,hq,hp⟩
      exact ⟨⟨⟨⟨hq.one_le,hhi⟩,hq⟩,by omega,hp.squarefree⟩,hp⟩
  unfold primePairWeight
  rw [OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.diagonal,← he]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hp : (2*q-1).Prime
  · rw [if_pos hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have hs := (Finset.mem_filter.mp hq).2.2
    rw [if_neg hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun hpow => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hpow⟩)),mul_zero]

/-- Comparison with the unweighted count only uses the two dyadic endpoints. -/
theorem pair_weight_sandwich (N : ℕ) (hN : 2 ≤ N) :
    (primePairSet N).card*(Real.log N)^2/2 ≤ primePairWeight N ∧
    primePairWeight N ≤ 2*(primePairSet N).card*(Real.log N)^2 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have localBounds (q : ℕ) (hq : q ∈ primePairSet N) :
      (Real.log N)^2/2 ≤ Real.log q * Real.log (2*q-1 : ℕ) ∧
      Real.log q * Real.log (2*q-1 : ℕ) ≤ 2*(Real.log N)^2 := by
    obtain ⟨hI,hqp,hmp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hI
    have hq2 := hqp.two_le
    have hmq : N ≤ 2*q-1 := by omega
    have hqs : N ≤ q^2 := calc
      N ≤ 2*q := by omega
      _ ≤ q*q := Nat.mul_le_mul_right q hq2
      _ = q^2 := by ring
    have hmN : 2*q-1 ≤ N^2 := calc
      2*q-1 ≤ 2*N := by omega
      _ ≤ N*N := Nat.mul_le_mul_right N hN
      _ = N^2 := by ring
    have lq := Real.log_le_log hNpos (show (N:ℝ) ≤ (q:ℝ)^2 by exact_mod_cast hqs)
    have lm := Real.log_le_log hNpos (show (N:ℝ) ≤ ((2*q-1:ℕ):ℝ) by exact_mod_cast hmq)
    have lq' := Real.log_le_log (show (0:ℝ) < q by exact_mod_cast hqp.pos)
      (show (q:ℝ) ≤ N by exact_mod_cast hhi)
    have lm' := Real.log_le_log (show (0:ℝ) < ((2*q-1:ℕ):ℝ) by exact_mod_cast hmp.pos)
      (show ((2*q-1:ℕ):ℝ) ≤ (N:ℝ)^2 by exact_mod_cast hmN)
    rw [Real.log_pow] at lq lm'
    norm_num at lq lm'
    have hq0 := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hqp.one_le)
    constructor
    · nlinarith [mul_le_mul (show Real.log N/2 ≤ Real.log q by linarith) lm hlog hq0]
    · nlinarith [mul_le_mul lq' lm' (hlog.trans lm) hlog]
  have lo := Finset.sum_le_sum (s:=primePairSet N) (fun q hq => (localBounds q hq).1)
  have hi := Finset.sum_le_sum (s:=primePairSet N) (fun q hq => (localBounds q hq).2)
  simp only [Finset.sum_const,nsmul_eq_mul] at lo hi
  rw [primePairWeight_eq_sum]
  constructor <;> linarith

/-- A fixed saving on the normalized twist characterizes a positive lower density at
the Hardy–Littlewood scale, whenever the normalized duality error tends to zero. -/
theorem positive_density_iff_twist_margin (T : ℕ → ℝ)
    (h : Tendsto (fun N : ℕ => primePairWeight N/N - ErdosSeriesLimit.twinPrimeConstant + T N/N)
      atTop (𝓝 0)) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*((N:ℝ)/(Real.log N)^2) ≤ ((primePairSet N).card : ℝ)) ↔
    (∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, T N/N ≤ ErdosSeriesLimit.twinPrimeConstant-η) := by
  constructor
  · rintro ⟨c,hc,hg⟩
    refine ⟨c/4,by positivity,?_⟩
    filter_upwards [hg,eventually_ge_atTop (2:ℕ),h.eventually (gt_mem_nhds
      (show (0:ℝ)<c/4 by positivity))] with N hG hN hsmall
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hl : 0 < (Real.log N)^2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1<N by omega)))
    rw [← mul_div_assoc,div_le_iff₀ hl] at hG
    have hb := (pair_weight_sandwich N hN).1
    have hw : c/2 ≤ primePairWeight N/N := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  · rintro ⟨η,hη,ht⟩
    refine ⟨η/4,by positivity,?_⟩
    filter_upwards [ht,eventually_ge_atTop (2:ℕ),h.eventually (lt_mem_nhds
      (show -(η/2)<(0:ℝ) by linarith))] with N hT hN hsmall
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hl : 0 < (Real.log N)^2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1<N by omega)))
    have hw : η/2 ≤ primePairWeight N/N := by linarith
    have hb := (pair_weight_sandwich N hN).2
    have hW := (le_div_iff₀ hn).mp hw
    rw [← mul_div_assoc,div_le_iff₀ hl]
    linarith

end
end Erdos287PrimeTheory
