import Erdos287PrimeTheory.Sieve.RoughCountBounds
import Erdos287PrimeTheory.DyadicChen

/-! The tenth-root base count for the weighted Chen inequality.
The limiting level is approached from below, as required by BV. -/

open Filter Finset Set Chen.LinearSieve Erdos287PrimeTheory.ContinuousRosser
open scoped Topology Classical
namespace Erdos287PrimeTheory.RoughSieve
noncomputable section

local notation "C₂" => ErdosSeriesLimit.twinPrimeConstant
local notation "L" => linearSieveInitialConstant

private theorem upper_envelope (u : ℝ) (hu : 3 ≤ u) : L/u ≤ upperLinearSieveFunction u := by
  have cont : ContinuousOn (fun t : ℝ => t*upperLinearSieveFunction t) (Set.Ici 3) :=
    continuousOn_id.mul (continuousOn_upperLinearSieveFunction.mono (fun _ hx => by
      change (1:ℝ) < _; change (3:ℝ) ≤ _ at hx; linarith))
  have mono : MonotoneOn (fun t : ℝ => t*upperLinearSieveFunction t) (Set.Ici 3) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => lowerLinearSieveFunction (t-1))
      (convex_Ici _) cont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_mul_upperLinearSieveFunction t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (lowerLinearSieveFunction_bounds _ (by change 3 < t at ht; linarith)).1
  have h := mono (a:=3) (b:=u) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  change 3 * upperLinearSieveFunction 3 ≤ u * upperLinearSieveFunction u at h
  rw [upperLinearSieveFunction_initial 3 (by norm_num) le_rfl] at h
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  linarith

/-- Integration of the delay equation above the initial strip gives the
elementary logarithmic lower envelope, including its value at s=5. -/
theorem lower_envelope_above_four (s : ℝ) (hs : 4 ≤ s) :
    L*Real.log (s-1)/s ≤ lowerLinearSieveFunction s := by
  let G := fun t : ℝ => t*lowerLinearSieveFunction t - L*Real.log (t-1)
  have cont : ContinuousOn G (Set.Ici 4) := by
    apply (continuousOn_id.mul (continuousOn_lowerLinearSieveFunction.mono (fun _ h => by
      change (2:ℝ) ≤ _; change (4:ℝ) ≤ _ at h; linarith))).sub
    apply continuousOn_const.mul
    apply (continuousOn_id.sub continuousOn_const).log
    intro x hx
    change (4:ℝ) ≤ x at hx
    change x-1 ≠ 0
    linarith
  have mono : MonotoneOn G (Set.Ici 4) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => upperLinearSieveFunction (t-1) - L/(t-1))
      (convex_Ici _) cont
    · intro t ht
      rw [interior_Ici] at ht
      change 4 < t at ht
      have h := (((hasDerivAt_id t).sub_const 1).log (by change t-1 ≠ 0; linarith)).const_mul L
      have hh : HasDerivAt (fun x : ℝ => L*Real.log (x-1)) (L/(t-1)) t := by
        simpa [div_eq_mul_inv] using h
      exact ((hasDerivAt_mul_lowerLinearSieveFunction t (by linarith)).sub hh).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonneg.mpr (upper_envelope _ (by change 4 < t at ht; linarith))
  have h := mono (a:=4) (b:=s) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  dsimp [G] at h
  rw [lowerLinearSieveFunction_initial 4 (by norm_num) le_rfl] at h
  apply (div_le_iff₀ (by linarith : 0 < s)).mpr
  linarith

theorem twin_constant_lower : (659/1000:ℝ) ≤ C₂ := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds twin_product_limit
  filter_upwards [eventually_ge_atTop (997:ℕ)] with n hn
  have h := (Rat.cast_lt (K:=ℝ)).mpr (Erdos287RefinedConstants.product_lower hn)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  exact h.le

theorem twin_constant_pos : 0 < C₂ := by linarith [twin_constant_lower]

private theorem log_ratio_tenth : Tendsto (fun N : ℕ => Real.log (rootCutoff 10 N)/Real.log N) atTop (𝓝 (1/10:ℝ)) := by
  let t (N : ℕ) := (2*(N:ℝ))^(1/10:ℝ)
  have H : Tendsto t atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small (c : ℝ) : Tendsto (fun N : ℕ => c/Real.log N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop logs
  have plus := (small (Real.log 2)).const_mul (1/10:ℝ)
  have upper := (tendsto_const_nhds (x:=(1/10:ℝ))).add plus
  have lower := upper.sub (small (Real.log 2))
  simp only [mul_zero,add_zero,sub_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  all_goals filter_upwards [H.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with N ht hn
  all_goals
    have Lp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    have hh := log_floor_cutoff_bounds (t N) ht
    have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have eqn : Real.log (t N) = (1/10:ℝ)*(Real.log 2+Real.log N) := by
      dsimp [t]; rw [Real.log_rpow (by positivity),Real.log_mul (by norm_num) hN.ne']
    change 0 < Real.log (rootCutoff 10 N) ∧ _ at hh
    rw [eqn] at hh
    obtain ⟨_,h₁,h₂,_⟩ := hh
    change Real.log (rootCutoff 10 N) ≤ _ at h₁
    change _ ≤ Real.log (rootCutoff 10 N)+Real.log 2 at h₂
    field_simp
    linarith

private theorem tenth_product : Tendsto (fun N : ℕ =>
    sieveProduct (oddPrimes (rootCutoff 10 N)) primeDensity (rootCutoff 10 N+1)*Real.log N)
    atTop (𝓝 (20*C₂*Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (product_limit.comp (cutoff_tendsto 10 (by decide))).div log_ratio_tenth (by norm_num)
  rw [show (2*C₂*Real.exp (-Real.eulerMascheroniConstant))/(1/10) =
    20*C₂*Real.exp (-Real.eulerMascheroniConstant) by ring] at h
  apply h.congr'
  filter_upwards [(cutoff_tendsto 10 (by decide)).eventually_gt_atTop 1,eventually_gt_atTop (1:ℕ)] with N hz hn
  have hz' := Real.log_pos (show (1:ℝ)<rootCutoff 10 N by exact_mod_cast hz)
  have hn' := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change (sieveProduct (oddPrimes (rootCutoff 10 N)) primeDensity (rootCutoff 10 N+1)*
    Real.log (rootCutoff 10 N))/(Real.log (rootCutoff 10 N)/Real.log N) = _
  field_simp

private theorem compact_ratio {s r : ℝ} (hs : 2 < s) (hr : r < lowerLinearSieveFunction s) :
    ∀ᶠ N : ℕ in atTop, r ≤
      rosserEval (oddPrimes (rootCutoff 10 N)) primeDensity (rootCutoff 10 N+1) false (sieveLevel 10 s N) /
      sieveProduct (oddPrimes (rootCutoff 10 N)) primeDensity (rootCutoff 10 N+1) := by
  let a := (s+2)/2
  let ε := (lowerLinearSieveFunction s-r)/2
  have ha : 2 < a := by dsimp [a]; linarith
  have ha' : a < s := by dsimp [a]; linarith
  have hz := cutoff_tendsto 10 (by decide)
  have hd : Tendsto (sieveLevel 10 s) atTop atTop := (tendsto_rpow_atTop (by linarith : 0 < s)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hz)
  have par := (parameter_power s).comp hz
  have bas := hd.eventually (eventually_rosser_lower_polynomial_compact a (s+1) ε ha
    (by linarith) (by dsimp [ε]; linarith))
  have prof := (continuousOn_lowerLinearSieveFunction.continuousAt (Ici_mem_nhds hs)).tendsto.comp par
  have nears := prof.eventually (lt_mem_nhds (show r+ε < lowerLinearSieveFunction s by dsimp [ε]; linarith))
  filter_upwards [bas,hz.eventually_ge_atTop 2,par.eventually (lt_mem_nhds ha'),
    par.eventually (gt_mem_nhds (show s < s+1 by linarith)),nears] with N h hz' haN hbN hN
  let z := rootCutoff 10 N
  let V := sieveProduct (oddPrimes z) primeDensity (z+1)
  have Vp : 0 < V := primeDensity_sieveProduct_pos _ (fun _ => primes) (fun _ p => (sizes p).1) _
  have HH := h z hz' haN.le hbN.le (oddPrimes z) (fun _ => primes) (fun _ hp => (sizes hp).1)
  apply (le_div_iff₀ Vp).mpr
  apply le_trans _ HH
  rw [mul_comm r]
  apply mul_le_mul_of_nonneg_left _ Vp.le
  change r+ε < lowerLinearSieveFunction (sieveParameter (sieveLevel 10 s N) ((z:ℝ)+1)) at hN
  linarith

private theorem count_at_level {s c : ℝ} (hs : 2 < s) (hs' : s < 5)
    (hc : 2*c < lowerLinearSieveFunction s * (20*C₂*Real.exp (-Real.eulerMascheroniConstant))) :
    ∀ᶠ N : ℕ in atTop, c*N/(Real.log N)^2 ≤ (count N (rootCutoff 10 N):ℝ) := by
  let K := 20*C₂*Real.exp (-Real.eulerMascheroniConstant)
  have hC := twin_constant_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have hbetween : 2*c/K < lowerLinearSieveFunction s := (div_lt_iff₀ hK).mpr hc
  obtain ⟨r,hr,hr'⟩ := exists_between hbetween
  have hrK := (div_lt_iff₀ hK).mp hr
  let η := (r*K/2-c)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have low := (tenth_product.const_mul r).eventually (lt_mem_nhds (show 2*(c+η) < r*K by dsimp [η]; linarith))
  have pol : ∀ᶠ N : ℕ in atTop, 2*(c+η) ≤ rosserEval (oddPrimes (rootCutoff 10 N)) primeDensity
      (rootCutoff 10 N+1) false (sieveLevel 10 s N)*Real.log N := by
    filter_upwards [compact_ratio hs hr',low,eventually_gt_atTop (1:ℕ)] with N ratio weight hn
    have Vp := primeDensity_sieveProduct_pos (oddPrimes (rootCutoff 10 N))
      (fun _ => primes) (fun _ hp => (sizes hp).1) (rootCutoff 10 N+1)
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ Vp).mp ratio)
      (Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)).le
    change 2*(c+η) < r*(_*Real.log (N:ℝ)) at weight
    linarith only [weight,h]
  let β := (s/10+1/2)/2
  have H := count_of_polynomial (β:=β) (A:=c+η) (η:=η)
    (by dsimp [β]; linarith) (by dsimp [β]; linarith) hη (rootCutoff 10) (sieveLevel 10 s)
    ((level_gt_one 10 (by decide) (by linarith)).and
      (level_supported 10 (by linarith) (by dsimp [β]; norm_num; linarith))) pol
  simpa only [add_sub_cancel_right] using H

/-- Any constant strictly smaller than `4 log 4` is admissible in units
`C₂ N/log² N`. The BV-supported levels approach 5 from below. -/
theorem tenth_count_below {b : ℝ} (hb : b < 4*Real.log 4) :
    ∀ᶠ N : ℕ in atTop, b*(C₂*((N:ℝ)/(Real.log N)^2)) ≤ (count N (rootCutoff 10 N):ℝ) := by
  let K := 20*C₂*Real.exp (-Real.eulerMascheroniConstant)
  have hC := twin_constant_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have five := lower_envelope_above_four 5 (by norm_num)
  rw [linearSieveInitialConstant_eq_two_exp_eulerMascheroni,
    show (5:ℝ)-1=4 by norm_num] at five
  have expid : Real.exp Real.eulerMascheroniConstant*Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have htarget : 2*(b*C₂) < lowerLinearSieveFunction 5 * K := by
    have h := mul_le_mul_of_nonneg_right five hK.le
    apply lt_of_lt_of_le _ h
    dsimp [K]
    calc
      _ < 8*C₂*Real.log 4 := by nlinarith only [mul_lt_mul_of_pos_right hb hC]
      _ = 8*C₂*Real.log 4*(Real.exp Real.eulerMascheroniConstant*Real.exp (-Real.eulerMascheroniConstant)) := by rw [expid,mul_one]
      _ = _ := by ring
  have hcont := (continuousOn_lowerLinearSieveFunction.continuousAt (Ici_mem_nhds (show (2:ℝ)<5 by norm_num))).tendsto.mul_const K
  have near : ∀ᶠ s : ℝ in 𝓝[<] 5, 2*(b*C₂) < lowerLinearSieveFunction s*K :=
    (hcont.eventually (lt_mem_nhds htarget)).filter_mono nhdsWithin_le_nhds
  have above : ∀ᶠ s : ℝ in 𝓝[<] 5, 2 < s := (lt_mem_nhds (by norm_num : (2:ℝ)<5)).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ s : ℝ in 𝓝[<] 5, s < 5 := self_mem_nhdsWithin
  obtain ⟨s,h,ha,hb'⟩ := (near.and (above.and below)).exists
  filter_upwards [count_at_level ha hb' h] with N hN
  calc
    _ = (b*C₂)*(N:ℝ)/(Real.log N)^2 := by ring
    _ ≤ _ := hN

/-- The base-count input with exactly the weak roughness predicate used by
the finite weighted Chen inequality. -/
theorem tenth_rough_for_chen : ∀ᶠ N : ℕ in atTop,
    (4*Real.log 4-1/100)*(C₂*((N:ℝ)/(Real.log N)^2)) ≤ ((Chen.roughPrimes N).card:ℝ) := by
  filter_upwards [tenth_count_below (b:=4*Real.log 4-1/100) (by linarith)] with N hN
  apply hN.trans
  rw [count_root_eq 10 N (by decide)]
  exact_mod_cast Finset.card_le_card (show
    (Erdos287SquareDivisors.dyadicPrimes N).filter (fun q => ∀ p : ℕ, p.Prime → p^10 ≤ 2*N → ¬p∣2*q-1) ⊆
    Chen.roughPrimes N from by
      intro q hq
      obtain ⟨hband, hrough⟩ := mem_filter.mp hq
      obtain ⟨hband,hlo⟩ := mem_filter.mp hband
      obtain ⟨hib,hprime⟩ := mem_filter.mp hband
      obtain ⟨_,hle⟩ := mem_Icc.mp hib
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hle⟩,hprime⟩,?_⟩
      apply List.all_eq_true.mpr
      intro p hp
      apply decide_eq_true
      have pp := Nat.prime_of_mem_primeFactorsList hp
      have hne : 2*q-1 ≠ 0 := by have := hprime.two_le; omega
      have hd := (Nat.mem_primeFactorsList_iff_dvd hne pp).mp hp
      by_contra! hsmall
      exact hrough p pp hsmall.le hd)

end
end Erdos287PrimeTheory.RoughSieve

namespace Erdos287PrimeTheory.Chen

/-- Only the combined arithmetic upper estimate on the two positive loss
counts remains. The rough base count and the squareful error are unconditional. -/
theorem dyadic_chen_of_combined_upper
    (hupper : ∀ᶠ N : ℕ in atTop, (distinctLoss N : ℝ) + (tripleCount N : ℝ) ≤
      2*((∫ t in (1/10 : ℝ)..(1/3), chenLoss t)+1/100)*
        (ErdosSeriesLimit.twinPrimeConstant*((N:ℝ)/(Real.log N)^2))) :
    ∀ᶠ N : ℕ in atTop, (1/25:ℝ)*(ErdosSeriesLimit.twinPrimeConstant*((N:ℝ)/(Real.log N)^2))
      ≤ (goodCount N:ℝ) :=
  dyadic_chen_of_model_estimates RoughSieve.twin_constant_pos RoughSieve.tenth_rough_for_chen hupper

end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.RoughSieve.tenth_rough_for_chen
#print axioms Erdos287PrimeTheory.Chen.dyadic_chen_of_combined_upper
