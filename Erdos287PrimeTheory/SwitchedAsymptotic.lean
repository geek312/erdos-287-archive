import Erdos287PrimeTheory.Sieve.ChenLossNormalization
import Erdos287PrimeTheory.SwitchedLinear

/-! The absolute normalization of the switched upper sieve at a fourth-root cutoff. -/
open Filter Finset Chen.LinearSieve Erdos287PrimeTheory.RoughSieve
open scoped Topology Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

local notation "C₂" => ErdosSeriesLimit.twinPrimeConstant

/-- The inclusive prime cutoff in the switched sieve. -/
abbrev switchedCutoff := rootCutoff 4

private abbrev V (N : ℕ) := sieveProduct (oddPrimes (switchedCutoff N)) primeDensity (switchedCutoff N+1)
private abbrev poly (N : ℕ) (D : ℝ) := rosserEval (oddPrimes (switchedCutoff N)) primeDensity (switchedCutoff N+1) true D

/-- The finite discrepancy paid once for each supported odd squarefree divisor. -/
def switchedRemainder (N : ℕ) (D B : ℝ) :=
  ∑ d ∈ (RoughSieve.primorial (switchedCutoff N)).divisors.filter (fun d : ℕ => (d:ℝ) < D),
    |(switchAP N d:ℝ) - B/(d.totient:ℝ)|

private theorem cutoff_le_half : ∀ᶠ N : ℕ in atTop, switchedCutoff N ≤ N/2 := by
  filter_upwards [eventually_ge_atTop (10:ℕ)] with N hn
  by_contra! h
  have hh := (le_rootCutoff_iff (by decide : 0<4) N _).mp (Nat.succ_le_of_lt h)
  have hh' : 2*N < (N/2+1)^4 := by
    have h1 : 5 ≤ N/2 := by omega
    have h2 : 2*N ≤ 4*(N/2)+2 := by omega
    nlinarith [Nat.le_mul_self (N/2)]
  exact (not_le.mpr hh') hh

private theorem fourth_log_ratio : Tendsto (fun N : ℕ => Real.log (switchedCutoff N)/Real.log N) atTop (𝓝 (1/4:ℝ)) := by
  let t (N : ℕ) := (2*(N:ℝ))^(1/4:ℝ)
  have H : Tendsto t atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small (c : ℝ) : Tendsto (fun N : ℕ => c/Real.log N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop logs
  have plus := (small (Real.log 2)).const_mul (1/4:ℝ)
  have upper := (tendsto_const_nhds (x:=(1/4:ℝ))).add plus
  have lower := upper.sub (small (Real.log 2))
  simp only [mul_zero,add_zero,sub_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  all_goals filter_upwards [H.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with N ht hn
  all_goals
    have Lp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    have hh := log_floor_cutoff_bounds (t N) ht
    have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have eqn : Real.log (t N) = (1/4:ℝ)*(Real.log 2+Real.log N) := by
      dsimp [t]; rw [Real.log_rpow (by positivity),Real.log_mul (by norm_num) hN.ne']
    change 0 < Real.log (switchedCutoff N) ∧ _ at hh
    rw [eqn] at hh
    obtain ⟨_,h₁,h₂,_⟩ := hh
    change Real.log (switchedCutoff N) ≤ _ at h₁
    change _ ≤ Real.log (switchedCutoff N)+Real.log 2 at h₂
    field_simp
    linarith

private theorem fourth_product {z : ℕ → ℕ} (hz : Tendsto z atTop atTop)
    (hzlog : Tendsto (fun N : ℕ => Real.log (z N)/Real.log N) atTop (𝓝 (1/4:ℝ))) :
    Tendsto (fun N : ℕ => sieveProduct (oddPrimes (z N)) primeDensity (z N+1)*Real.log N)
    atTop (𝓝 (8*C₂*Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (product_limit.comp hz).div hzlog (by norm_num)
  rw [show (2*C₂*Real.exp (-Real.eulerMascheroniConstant))/(1/4) =
    8*C₂*Real.exp (-Real.eulerMascheroniConstant) by ring] at h
  apply h.congr'
  filter_upwards [hz.eventually_gt_atTop 1,eventually_gt_atTop (1:ℕ)] with N hz hn
  have hz' := Real.log_pos (show (1:ℝ)<z N by exact_mod_cast hz)
  have hn' := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change (sieveProduct (oddPrimes (z N)) primeDensity (z N+1)*Real.log (z N))/(Real.log (z N)/Real.log N) = _
  field_simp

/-- At fourth-root cutoff and asymptotic sieve parameter 2, the actual finite
upper Rosser polynomial has upper constant 8 C₂ on multiplication by log N. -/
theorem rosser_at_fourth_scale {z : ℕ → ℕ} (hz : Tendsto z atTop atTop)
    (hzlog : Tendsto (fun N : ℕ => Real.log (z N)/Real.log N) atTop (𝓝 (1/4:ℝ)))
    {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hs : Tendsto (fun N => sieveParameter (D N) ((z N:ℝ)+1)) atTop (𝓝 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, rosserEval (oddPrimes (z N)) primeDensity (z N+1) true (D N)*Real.log N ≤ 8*C₂+ε := by
  let k := 8*C₂*Real.exp (-Real.eulerMascheroniConstant)
  have hk : 0 < k := by dsimp [k]; positivity [twin_constant_pos]
  let δ := ε/(2*k)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have expid : Real.exp (-Real.eulerMascheroniConstant)*Real.exp Real.eulerMascheroniConstant=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have coeff : k*(2*Real.exp Real.eulerMascheroniConstant/2+δ) < 8*C₂+ε := by
    have h1 : k*Real.exp Real.eulerMascheroniConstant=8*C₂ := by dsimp [k]; rw [mul_assoc,expid,mul_one]
    have h2 : k*δ=ε/2 := by dsimp [δ]; field_simp
    rw [mul_add]; linarith only [h1,h2,hε]
  have model := (fourth_product hz hzlog).mul (((tendsto_const_nhds (x:=2*Real.exp Real.eulerMascheroniConstant)).div hs (by norm_num)).add_const δ)
  have finite := hD.eventually (eventually_rosser_upper_polynomial_calibrated (3/2) (5/2) δ
    (by norm_num) (by norm_num) (by norm_num) hδ)
  filter_upwards [finite,hs.eventually_const_lt (by norm_num : (3/2:ℝ)<2),
    hs.eventually_lt_const (by norm_num : (2:ℝ)<5/2), hz.eventually_ge_atTop 2,
    model.eventually_lt_const coeff,eventually_ge_atTop (2:ℕ)] with N hn hlo hhi hz hmod hN
  have h := hn (z N) hz hlo.le hhi.le (oddPrimes (z N))
    (fun _ => primes) (fun _ hp => (sizes hp).1)
  have hlog := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega))
  apply (mul_le_mul_of_nonneg_right h hlog).trans
  change sieveProduct (oddPrimes (z N)) primeDensity (z N+1) * _ * Real.log N ≤ _
  rw [mul_right_comm]
  exact hmod.le

theorem switched_rosser_polynomial {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hs : Tendsto (fun N => sieveParameter (D N) ((switchedCutoff N:ℝ)+1)) atTop (𝓝 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, poly N (D N)*Real.log N ≤ 8*C₂+ε :=
  rosser_at_fourth_scale (cutoff_tendsto 4 (by decide)) fourth_log_ratio hD hs hε

/-- Combining the mass of the triangular rows with the absolute discrepancy
retains an arbitrarily small additive error at the normalized scale. -/
theorem switched_from_rows {B D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hs : Tendsto (fun N => sieveParameter (D N) ((switchedCutoff N:ℝ)+1)) atTop (𝓝 2))
    (hB : ∀ᶠ N : ℕ in atTop, 0 ≤ B N)
    (hmass : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, B N*Real.log N/N ≤ switchedCoefficient/4+δ)
    (hrem : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      switchedRemainder N (D N) (B N) ≤ δ*((N:ℝ)/(Real.log N)^2))
    {c : ℝ} (hc : 2*switchedCoefficient*C₂ < c) :
    ∀ᶠ N : ℕ in atTop, (tripleCount N:ℝ) ≤ c*((N:ℝ)/(Real.log N)^2) := by
  have cont : ContinuousAt (fun δ : ℝ => (switchedCoefficient/4+δ)*(8*C₂+δ)+δ) 0 := by fun_prop
  have near : ∀ᶠ δ : ℝ in 𝓝[>] 0, (switchedCoefficient/4+δ)*(8*C₂+δ)+δ < c :=
    (cont.tendsto.eventually (gt_mem_nhds (by linarith only [hc]))).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,good,hδ⟩ := (near.and pos).exists
  filter_upwards [cutoff_le_half,hD.eventually_gt_atTop 1,hB,hmass δ hδ,hrem δ hδ,
    switched_rosser_polynomial hD hs hδ,eventually_gt_atTop (1:ℕ)] with N hz hd bb m rem p hn
  have ln := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let A := switchedCoefficient/4+δ
  let P := 8*C₂+δ
  have ppos : 0 ≤ P := by dsimp [P]; linarith [twin_constant_pos]
  have bp : B N ≤ A*N/Real.log N := (le_div_iff₀ ln).mpr ((div_le_iff₀ npos).mp m)
  have pp : poly N (D N) ≤ P/Real.log N := (le_div_iff₀ ln).mpr p
  have finite := switched_rosser_upper hz hd (B N)
  calc
    _ ≤ B N*poly N (D N)+switchedRemainder N (D N) (B N) := finite
    _ ≤ (A*N/Real.log N)*(P/Real.log N)+δ*((N:ℝ)/(Real.log N)^2) :=
      add_le_add ((mul_le_mul_of_nonneg_left pp bb).trans (mul_le_mul_of_nonneg_right bp (div_nonneg ppos ln.le))) rem
    _ = (A*P+δ)*((N:ℝ)/(Real.log N)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right good.le (by positivity)

/-- Endpoint at the error allocation used by the dyadic Chen certificate. -/
theorem switched_upper_of_rows {B D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hs : Tendsto (fun N => sieveParameter (D N) ((switchedCutoff N:ℝ)+1)) atTop (𝓝 2))
    (hB : ∀ᶠ N : ℕ in atTop, 0 ≤ B N)
    (hmass : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, B N*Real.log N/N ≤ switchedCoefficient/4+δ)
    (hrem : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      switchedRemainder N (D N) (B N) ≤ δ*((N:ℝ)/(Real.log N)^2)) :
    SwitchedTripleUpper := by
  have hc : 2*switchedCoefficient*C₂ < 2*(switchedCoefficient+1/200)*C₂ := by
    linarith only [twin_constant_pos]
  simpa only [SwitchedTripleUpper,mul_assoc] using switched_from_rows hD hs hB hmass hrem hc

/-- Dividing by four leaves room for the modulus 4d in the double mean theorem. -/
def caiLuLevel (b : ℕ) (N : ℕ) : ℝ :=
  (2*(N:ℝ))^(1/2:ℝ)/(4*(Real.log (2*(N:ℝ)))^b)

theorem caiLu_log_ratio (b : ℕ) :
    Tendsto (fun N : ℕ => Real.log (caiLuLevel b N)/Real.log N) atTop (𝓝 (1/2:ℝ)) := by
  let X (N : ℕ) := 2*(N:ℝ)
  have hX : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have lnN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lnX := Real.tendsto_log_atTop.comp hX
  have ratio : Tendsto (fun N => Real.log (X N)/Real.log N) atTop (𝓝 1) := by
    have a := (tendsto_const_nhds (x:=Real.log 2)).div_atTop lnN
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add a
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
    have hn' : (1:ℝ)<N := by exact_mod_cast hn
    have hp := Real.log_pos hn'
    change 1+Real.log 2/Real.log N = Real.log (2*(N:ℝ))/Real.log N
    rw [Real.log_mul (by norm_num) (by linarith : (N:ℝ)≠0)]
    field_simp
    ring
  have small : Tendsto (fun N => Real.log (Real.log (X N))/Real.log N) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lnX).mul ratio
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [lnX.eventually_gt_atTop 0] with N hn
    change Real.log (Real.log (X N))/Real.log (X N)*(Real.log (X N)/Real.log N) = _
    exact div_mul_div_cancel₀ (ne_of_gt hn)
  have h := (ratio.const_mul (1/2:ℝ)).sub
    (((tendsto_const_nhds (x:=Real.log 4)).div_atTop lnN).add (small.const_mul (b:ℝ)))
  simp only [mul_one,mul_zero,add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [hX.eventually_gt_atTop 1] with N hn
  have hp : 0 < X N := by linarith
  have hl := Real.log_pos hn
  change 1/2*(Real.log (X N)/Real.log N) -
    (Real.log 4/Real.log N + (b:ℝ)*(Real.log (Real.log (X N))/Real.log N)) =
    Real.log ((X N)^(1/2:ℝ)/(4*Real.log (X N)^b))/Real.log N
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num : (4:ℝ)≠0) (pow_ne_zero b hl.ne'),Real.log_rpow hp,Real.log_pow]
  ring

theorem caiLuLevel_limits (b : ℕ) :
    Tendsto (caiLuLevel b) atTop atTop ∧
    Tendsto (fun N => sieveParameter (caiLuLevel b N) ((switchedCutoff N:ℝ)+1)) atTop (𝓝 2) := by
  let X (N : ℕ) := 2*(N:ℝ)
  have hX : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have lnN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have level := caiLu_log_ratio b
  have logs : Tendsto (fun N : ℕ => Real.log (caiLuLevel b N)) atTop atTop := by
    apply (level.pos_mul_atTop (by norm_num) lnN).congr'
    filter_upwards [lnN.eventually_gt_atTop 0] with N hn
    exact div_mul_cancel₀ _ (ne_of_gt hn)
  constructor
  · apply (Real.tendsto_exp_atTop.comp logs).congr'
    filter_upwards [hX.eventually_gt_atTop 1] with N hn
    have hl := Real.log_pos hn
    have hh : 0 < X N := by linarith
    apply Real.exp_log
    change 0 < (X N)^(1/2:ℝ)/(4*Real.log (X N)^b)
    positivity
  · have dz := Real.tendsto_log_nat_add_one_sub_log.comp (cutoff_tendsto 4 (by decide))
    have tiny := dz.div_atTop lnN
    have zratio := fourth_log_ratio.add tiny
    rw [add_zero] at zratio
    have h := level.div zratio (by norm_num)
    norm_num1 at h
    apply h.congr'
    filter_upwards [lnN.eventually_gt_atTop 0] with N hn
    change (Real.log (caiLuLevel b N)/Real.log N) /
      (Real.log (switchedCutoff N)/Real.log N+
        (Real.log ((switchedCutoff N:ℝ)+1)-Real.log (switchedCutoff N))/Real.log N) =
      Real.log (caiLuLevel b N)/Real.log ((switchedCutoff N:ℝ)+1)
    rw [← add_div,add_sub_cancel]
    exact div_div_div_cancel_right₀ (ne_of_gt hn) _ _

/-- At the exact log-shaved square-root level, only the mass estimate and
the absolute progression remainders of the triangular rows remain as inputs. -/
theorem switched_upper_of_caiLu_rows (b : ℕ) (B : ℕ → ℝ)
    (hB : ∀ᶠ N : ℕ in atTop, 0 ≤ B N)
    (hmass : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, B N*Real.log N/N ≤ switchedCoefficient/4+δ)
    (hrem : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      switchedRemainder N (caiLuLevel b N) (B N) ≤ δ*((N:ℝ)/(Real.log N)^2)) : SwitchedTripleUpper :=
  switched_upper_of_rows (caiLuLevel_limits b).1 (caiLuLevel_limits b).2 hB hmass hrem

end
end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.Chen.switched_rosser_polynomial
#print axioms Erdos287PrimeTheory.Chen.switched_upper_of_caiLu_rows
