import ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds
import Erdos287PrimeTheory.Sieve.FiniteIdentification

/-! Continuous one-dimensional Rosser bounds for g(p) = 1/(p−1).

The calibrated finite-polynomial estimate comes from the Chen theorem
formalization pinned in `vendor/chen-rosser/UPSTREAM.md`, with the dimension-one
input supplied by the Erdős 287 interval Mertens theorem. The lemmas below
handle the moving level, the inclusive integer cutoff, the original non-strict
cubic gate, and the upper endpoint u = 1. -/

open Finset Filter Chen.LinearSieve
open scoped Topology

namespace Erdos287PrimeTheory.ContinuousRosser
noncomputable section

/-- A form of the lower linear sieve suited to rounded, moving levels and
varying sets of odd primes. Here z is the inclusive integer cutoff. -/
theorem eventually_ratio_lower (P : ℕ → Finset ℕ) (z : ℕ → ℕ) (D : ℕ → ℝ) {s : ℝ}
    (hs : 2 < s) (hs3 : s ≤ 3) (hD : Tendsto D atTop atTop)
    (hz : ∀ᶠ n in atTop, 2 ≤ z n)
    (hparam : Tendsto (fun n => sieveParameter (D n) ((z n : ℝ) + 1)) atTop (𝓝 s))
    (hP : ∀ n, ∀ p ∈ P n, p.Prime) (hodd : ∀ n, ∀ p ∈ P n, 2 < p)
    {c : ℝ} (hc : c < lowerInitial s) :
    ∀ᶠ n in atTop, c ≤ rosserEval (P n) primeDensity (z n + 1) false (D n) /
      sieveProduct (P n) primeDensity (z n + 1) := by
  let ε := (lowerInitial s - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let a := (s + 2) / 2
  let b := (s + 4) / 2
  have ha : 2 < a := by dsimp [a]; linarith
  have ha' : a < s := by dsimp [a]; linarith
  have hb' : s < b := by dsimp [b]; linarith
  have hb : b ≤ 4 := by dsimp [b]; linarith
  have bound := hD.eventually (eventually_rosser_lower_polynomial_calibrated a b ε ha
    (ha'.trans hb').le hb hε)
  have hprofile : ContinuousAt lowerInitial s := by
    unfold lowerInitial
    fun_prop (disch := linarith)
  have close := (hprofile.tendsto.comp hparam).eventually
    (lt_mem_nhds (show c + ε < lowerInitial s by dsimp [ε]; linarith))
  filter_upwards [bound, hz, hparam.eventually (lt_mem_nhds ha'),
    hparam.eventually (gt_mem_nhds hb'), close] with n h hn haₙ hbₙ hcₙ
  have ratio := h (z n) hn haₙ.le hbₙ.le (P n) (hP n) (hodd n)
  have V := primeDensity_sieveProduct_pos (P n) (hP n) (hodd n) (z n + 1)
  change c + ε < lowerInitial (sieveParameter (D n) ((z n : ℝ) + 1)) at hcₙ
  apply (le_div_iff₀ V).mpr
  apply le_trans _ ratio
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ V.le
  unfold lowerInitial at hcₙ
  linarith

theorem lower_ratio_liminf (P : ℕ → Finset ℕ) (z : ℕ → ℕ) (D : ℕ → ℝ) {s : ℝ}
    (hs : 2 < s) (hs3 : s ≤ 3) (hD : Tendsto D atTop atTop)
    (hz : ∀ᶠ n in atTop, 2 ≤ z n)
    (hparam : Tendsto (fun n => sieveParameter (D n) ((z n : ℝ) + 1)) atTop (𝓝 s))
    (hP : ∀ n, ∀ p ∈ P n, p.Prime) (hodd : ∀ n, ∀ p ∈ P n, 2 < p) :
    lowerInitial s ≤ liminf (fun n => rosserEval (P n) primeDensity (z n + 1) false (D n) /
      sieveProduct (P n) primeDensity (z n + 1)) atTop := by
  have lower (c : ℝ) (hc : c < lowerInitial s) :=
    eventually_ratio_lower P z D hs hs3 hD hz hparam hP hodd hc
  have lo := lower (lowerInitial s - 1) (by linarith)
  have hi (n : ℕ) : rosserEval (P n) primeDensity (z n + 1) false (D n) /
      sieveProduct (P n) primeDensity (z n + 1) ≤ 1 := by
    rw [div_le_one (primeDensity_sieveProduct_pos (P n) (hP n) (hodd n) _)]
    exact (rosserEval_bounds (P n) primeDensity (fun p hp =>
      let h := primeDensity_bounds (hP n p hp) (hodd n p hp)
      ⟨h.1, h.2.le⟩) _ _).1
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop hi) ⟨_, lo⟩).2
  exact lower

theorem parameter_power (s : ℝ) :
    Tendsto (fun n : ℕ => sieveParameter ((n : ℝ) ^ s) ((n : ℝ) + 1)) atTop (𝓝 s) := by
  have castLim := tendsto_natCast_atTop_atTop (R := ℝ)
  have delta := (Real.tendsto_log_comp_add_sub_log 1).comp castLim
  have logLarge := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 castLim)
  have small := delta.mul (tendsto_inv_atTop_zero.comp logLarge)
  have ratio := (tendsto_const_nhds (x := (1 : ℝ))).sub small
  have limit := ratio.const_mul s
  simp only [mul_zero, sub_zero, mul_one] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hl : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  change s * (1 - (Real.log ((n : ℝ) + 1) - Real.log n) *
    (Real.log ((n : ℝ) + 1))⁻¹) = sieveParameter ((n : ℝ) ^ s) ((n : ℝ) + 1)
  rw [sieveParameter, Real.log_rpow hn']
  field_simp
  ring

/-- The fixed-exponent lower linear sieve at the genuine level z^s, with
the inclusive cutoff p ≤ z. Both the changing prime set and the normalization
are the actual finite polynomials evaluated at that cutoff. -/
theorem lower_rosser_liminf {s : ℝ} (hs : 2 < s) (hs3 : s ≤ 3) :
    let P := fun n : ℕ => (Icc 3 n).filter Nat.Prime
    lowerInitial s ≤ liminf (fun n : ℕ =>
      rosserEval (P n) primeDensity (n + 1) false ((n : ℝ) ^ s) /
        sieveProduct (P n) primeDensity (n + 1)) atTop := by
  dsimp only
  apply lower_ratio_liminf (fun n : ℕ => (Icc 3 n).filter Nat.Prime) id
    (fun n : ℕ => (n : ℝ) ^ s) hs hs3
    ((tendsto_rpow_atTop (by linarith : 0 < s)).comp tendsto_natCast_atTop_atTop)
    (eventually_ge_atTop 2) (parameter_power s)
  · exact fun _ _ hp => (mem_filter.mp hp).2
  · exact fun _ _ hp => (mem_Icc.mp (mem_filter.mp hp).1).1

/-- The lower bound for the original weak cubic gates, including level
equalities. Rounding the global level to a half integer changes its relative
size by o(1) and identifies the two finite polynomials exactly. -/
theorem weak_cubic_lower_liminf {s : ℝ} (hs : 2 < s) (hs3 : s ≤ 3) :
    let P := fun n : ℕ => (Icc 3 n).filter Nat.Prime
    let ps := fun n : ℕ => descending (P n) (n + 1)
    lowerInitial s ≤ liminf (fun n : ℕ =>
      eval primeDensity (ps n) false ((n : ℝ) ^ s) / euler primeDensity (ps n)) atTop := by
  let P := fun n : ℕ => (Icc 3 n).filter Nat.Prime
  let x := fun n : ℕ => (n : ℝ) ^ s
  let D := fun n : ℕ => strictLevel (x n)
  have hP (n : ℕ) (p : ℕ) (hp : p ∈ P n) := (mem_filter.mp hp).2
  have hodd (n : ℕ) (p : ℕ) (hp : p ∈ P n) : 2 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < s)).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto D atTop atTop := tendsto_atTop_add_const_right _ (1 / 2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hx))
  have ratio : Tendsto (fun n => D n / x n) atTop (𝓝 1) := by
    have h := (tendsto_nat_floor_div_atTop.comp hx).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hx)
    simpa [D, strictLevel, add_div, Function.comp_def] using h
  have logLarge := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  have param : Tendsto (fun n => sieveParameter (D n) ((n : ℝ) + 1)) atTop (𝓝 s) := by
    have h := (parameter_power s).add ((ratio.log one_ne_zero).div_atTop logLarge)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hd.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hn hxₙ
    change sieveParameter (x n) ((n : ℝ) + 1) +
      Real.log (D n / x n) / Real.log ((n : ℝ) + 1) = _
    simp only [sieveParameter, Real.log_div hn.ne' hxₙ.ne']
    ring
  have lower := lower_ratio_liminf P id D hs hs3 hd (eventually_ge_atTop 2) param hP hodd
  refine lower.trans_eq (liminf_congr ?_)
  filter_upwards [param.eventually (lt_mem_nhds hs), hd.eventually_gt_atTop 0,
    eventually_ge_atTop (2 : ℕ)] with n hn hDn hn2
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog := (lt_div_iff₀ (Real.log_pos (show 1 < (n : ℝ) + 1 by linarith))).mp hn
  have hactive : ((n : ℝ) + 1) ^ 2 < D n := by
    apply (Real.log_lt_log_iff (by positivity) hDn).mp
    rw [Real.log_pow]
    simpa using hlog
  have h := eval_eq_strict (P n) primeDensity (fun p hp => by linarith [hodd n p hp])
    (Real.rpow_nonneg (Nat.cast_nonneg n) s) (n + 1) false 1 (by decide)
    (fun _ => by simpa [D, x] using hactive)
  simp only [Nat.cast_one, div_one] at h
  change rosserEval (P n) primeDensity (n + 1) false (D n) /
    sieveProduct (P n) primeDensity (n + 1) =
    eval primeDensity (descending (P n) (n + 1)) false (x n) /
      euler primeDensity (descending (P n) (n + 1))
  rw [euler_descending, show eval primeDensity (descending (P n) (n + 1)) false (x n) =
    rosserEval (P n) primeDensity (n + 1) false (D n) from h]

/-- Uniform upper estimate all the way to u=1. At the cube-root cutoff the
finite polynomial has already stabilized. Its weighted numerator tends to
2 exp γ there, and the product-ratio estimate transports it to every
inclusive cutoff in the specified strip. -/
theorem upper_rosser_closed_strip (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ z : ℕ, 2 ≤ z →
      1 ≤ sieveParameter D z → sieveParameter D z ≤ 2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        rosserEval P primeDensity (z + 1) true D ≤ sieveProduct P primeDensity (z + 1) *
          (upperInitial (sieveParameter D z) + ε) := by
  let A := 2 * Real.exp Real.eulerMascheroniConstant
  let B := A + ε / 2
  let δ := ε / 16
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let m := rosserCubeCutoff
  have hbase : Tendsto (fun D : ℝ => sieveParameter D (m D)) atTop (𝓝 3) :=
    sieveParameter_rosserCubeCutoff_tendsto
  have mLarge : Tendsto m atTop atTop := rosserCubeCutoff_tendsto
  have shift := (parameter_power 1).comp mLarge
  simp only [Real.rpow_one, Function.comp_def] at shift
  have hshift : Tendsto (fun D : ℝ => sieveParameter D ((m D : ℝ) + 1)) atTop (𝓝 3) := by
    have t := hbase.mul shift
    rw [mul_one] at t
    apply t.congr'
    filter_upwards [mLarge.eventually_ge_atTop 2] with D hm
    have hm' : (2 : ℝ) ≤ m D := by exact_mod_cast hm
    have hn := (Real.log_pos (show (1 : ℝ) < m D by linarith)).ne'
    simp only [sieveParameter]
    field_simp
  obtain ⟨K, hK, transport⟩ := rosser_upper_transport_numerator_bound
  have hnum := hbase.mul (((tendsto_const_nhds (x := A)).div hshift (by norm_num)).add_const δ)
  have hbudget : 3 * (A / 3 + δ) < B := by dsimp [B, δ]; linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp mLarge)
  have hsmall := ((tendsto_const_nhds (x := K * B)).div_atTop hlog).eventually
    (gt_mem_nhds (show 0 < ε / 2 by positivity))
  have hmBound := eventually_rosser_upper_polynomial_calibrated 2 3 δ (by norm_num)
    (by norm_num) (by norm_num) hδ
  filter_upwards [hmBound, hnum.eventually (gt_mem_nhds hbudget), mLarge.eventually_ge_atTop 2,
    hshift.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
    hbase.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
    hsmall, eventually_gt_atTop (1 : ℝ)] with D hpoly hbudget' hm hlow hbase' ht hD
  intro z hz hlowZ hhighZ P hP hodd
  have hmr : (2 : ℝ) ≤ m D := by exact_mod_cast hm
  have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hmz : m D ≤ z := by
    by_contra!
    have hzm : (z : ℝ) ≤ m D := by exact_mod_cast (show z ≤ m D by omega)
    have hh := sieveParameter_antitone hD (show (1 : ℝ) < z by linarith)
      (show (1 : ℝ) < m D by linarith) hzm
    linarith
  have cube := (rosserCubeCutoff_cube_bounds D (by linarith)).2
  change D ≤ (((m D + 1 : ℕ) : ℝ)) ^ 3 at cube
  have hcube : sieveParameter D ((m D : ℝ) + 1) ≤ 3 := by
    have hl := Real.log_le_log (by linarith : 0 < D) cube
    rw [Real.log_pow] at hl
    push_cast at hl
    exact (div_le_iff₀ (Real.log_pos (by linarith : 1 < (m D : ℝ) + 1))).mpr (by linarith)
  have hpol := hpoly (m D) hm hlow.le hcube P hP hodd
  rw [(rosserEval_eq_product_mul_relativeDefect P hP hodd _ _).2] at hpol
  have hlocal := (mul_le_mul_iff_right₀ (primeDensity_sieveProduct_pos P hP hodd _)).mp hpol
  change sieveParameter D (m D) * (A / sieveParameter D ((m D : ℝ) + 1) + δ) < B at hbudget'
  have hM := mul_le_mul_of_nonneg_left hlocal (by linarith : 0 ≤ sieveParameter D (m D))
  have he := transport D (m D) z hD hm hmz cube P hP hodd B (hM.trans hbudget'.le)
  have vpos : 0 < sieveParameter D z := by linarith
  change K * B / Real.log (m D) < ε / 2 at ht
  have heps := div_le_self hε.le hlowZ
  have htot : B + K * B / Real.log (m D) ≤ A + ε :=
    (add_le_add_right ht.le B).trans_eq (by dsimp [B]; ring)
  have hdiv : B / sieveParameter D z + K * B / (Real.log (m D) * sieveParameter D z) ≤
      A / sieveParameter D z + ε / sieveParameter D z := by
    calc
      _ = (B + K * B / Real.log (m D)) / sieveParameter D z := by ring
      _ ≤ (A + ε) / sieveParameter D z := div_le_div_of_nonneg_right htot vpos.le
      _ = _ := add_div _ _ _
  rw [(rosserEval_eq_product_mul_relativeDefect P hP hodd _ _).2]
  apply mul_le_mul_of_nonneg_left _ (primeDensity_sieveProduct_pos P hP hodd _).le
  change 1 + rosserRelativeDefect P (z + 1) true D ≤ A / sieveParameter D z + ε
  linarith

/-- The power-level formulation is uniform in the real exponent u,
including z^1 = z with all primes at the endpoint p = z included. -/
theorem upper_rosser_power_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ 2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        rosserEval P primeDensity (z + 1) true ((z : ℝ) ^ u) ≤
          sieveProduct P primeDensity (z + 1) * (upperInitial u + ε) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (upper_rosser_closed_strip ε hε)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop M] with z hz hzM
  intro u hu hu₂ P hP hodd
  have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlevel : (z : ℝ) ≤ (z : ℝ) ^ u := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ z) hu
  have param : sieveParameter ((z : ℝ) ^ u) z = u := by
    rw [sieveParameter, Real.log_rpow (by linarith : (0 : ℝ) < z)]
    field_simp [(Real.log_pos (by linarith : (1 : ℝ) < z)).ne']
  have h := hM _ (hzM.trans hlevel) z hz
  rw [param] at h
  exact h hu hu₂ P hP hodd

end
end Erdos287PrimeTheory.ContinuousRosser

#print axioms Erdos287PrimeTheory.ContinuousRosser.lower_rosser_liminf
#print axioms Erdos287PrimeTheory.ContinuousRosser.weak_cubic_lower_liminf
#print axioms Erdos287PrimeTheory.ContinuousRosser.upper_rosser_power_uniform
