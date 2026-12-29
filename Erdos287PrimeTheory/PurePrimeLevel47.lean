import Erdos287PrimeTheory.Pure47Mass
import Erdos287PrimeTheory.Pure47Mean
import Erdos287PrimeTheory.Pure47Cutoff
import Erdos287PrimeTheory.Pure47LowerLimit

/-! Elimination of the separate triprime distribution assumption at prime level 4/7. -/
open Filter Finset Real Chen.LinearSieve
open scoped Classical Topology
namespace Erdos287PrimeTheory
open RoughSieve ParameterizedChen Erdos287PrimeTheory.Chen
noncomputable section
local notation "C₂" => ErdosSeriesLimit.twinPrimeConstant
local notation "J" => tripleVolume (1/4)

namespace Pure47

private def mass (N : ℕ) := ∑ a ∈ rows N, clippedLiRow N a
private def moduli (N : ℕ) :=
  (RoughSieve.primorial (upperCut N)).divisors.filter fun d : ℕ => (d:ℝ)<upperLevel N

private theorem mass_nonneg (N : ℕ) : 0 ≤ mass N := by
  apply sum_nonneg
  rintro ⟨r,s⟩ ha
  obtain ⟨_,_,hp,_,hq,_,_,_,tri⟩ := mem_rows.mp ha
  have pp : (0:ℝ)<(r:ℝ)*s := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
  apply div_nonneg _ (by norm_num)
  apply intervalIntegral.integral_nonneg
  · apply max_le
    · apply (le_div_iff₀ pp).mpr
      have tr : (r:ℝ)*s^2 < 2*(N:ℝ) := by exact_mod_cast tri
      nlinarith only [tr]
    · exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (N:ℝ)≤2*N) pp.le
  · intro u hu
    have hr : (1:ℝ) ≤ s := by exact_mod_cast hq.one_le
    exact div_nonneg (by norm_num) (log_nonneg (hr.trans ((le_max_left ..).trans hu.1)))

/-- Every prime in the upper sieve lies below both prime factors of the row. -/
theorem coprime_on_sieve_support {N j z : ℕ} (hn : 1≤N) (hz : z ≤ switchedCutoff N)
    (hj : j ∣ RoughSieve.primorial z) {a : ℕ × ℕ} (ha : a ∈ rows N) :
    (a.1*a.2).Coprime j := by
  obtain ⟨r,s⟩ := a
  obtain ⟨_,_,hp,_,hq,_,cut,rs,_⟩ := mem_rows.mp ha
  have hX : (1:ℝ) ≤ 2*N := by exact_mod_cast (show 1≤2*N by omega)
  have floor : (switchedCutoff N:ℝ) ≤ (2*(N:ℝ))^(1/4:ℝ) := Nat.floor_le (by positivity)
  have zlt : (switchedCutoff N:ℝ)<r := floor.trans_lt ((rpow_le_rpow_of_exponent_le hX (by norm_num :
    (1/4:ℝ)≤3/11)).trans_lt cut)
  have zr : switchedCutoff N<r := by exact_mod_cast zlt
  apply Nat.Coprime.of_dvd_right hj
  apply Nat.Coprime.symm
  unfold RoughSieve.primorial
  apply Nat.coprime_prod_left_iff.mpr
  intro p hv
  have psmall := (mem_Icc.mp (mem_filter.mp hv).1).2
  have hpr := (mem_filter.mp hv).2
  apply hpr.coprime_iff_not_dvd.mpr
  intro hdiv
  rcases hpr.dvd_mul.mp hdiv with hr | hs
  · have he := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hr
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hs
    omega

private theorem supported_error {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (∑ j ∈ moduli N,
      |(tripleProgression N (3/11) j:ℝ)-mass N/(j.totient:ℝ)|) ≤ ε*((N:ℝ)/(log N)^2) := by
  obtain ⟨E,hE,mean⟩ := rough_triprime_progression_mean
  have lnN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have big := ((tendsto_pow_atTop (by decide : 2≠0)).comp lnN).eventually_ge_atTop (2*E/ε)
  filter_upwards [mean,big,lnN.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ),
    upperCut_le_fourth,upperLevel_le_mean] with N H large hlog hn hz hD
  change 1 ≤ log (N:ℝ) at hlog
  have npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lp : 0<log (N:ℝ) := by linarith
  have comp := log_le_log npos (show (N:ℝ)≤windowX N by dsimp [windowX]; linarith)
  have hlo : 1≤log (2*(N:ℝ)) := hlog.trans comp
  have bound : caiLuLevel 14 N ≤ N := by
    unfold caiLuLevel
    apply (div_le_iff₀ (by positivity)).mpr
    have X : (1:ℝ) ≤ 2*N := by exact_mod_cast (show 1≤2*N by omega)
    have rt := rpow_le_rpow_of_exponent_le X (by norm_num : (1/2:ℝ)≤1)
    rw [rpow_one] at rt
    have h := one_le_pow₀ hlo (n:=14)
    nlinarith only [rt,mul_nonneg npos.le (sub_nonneg.mpr h),npos.le]
  have incl : moduli N ⊆ oddSwitchModuli 14 N := by
    intro j hj
    obtain ⟨hm,hd⟩ := mem_filter.mp hj
    have dvd := (Nat.mem_divisors.mp hm).1
    have oddj := Odd.of_dvd_nat (odd_primorial (upperCut N)) dvd
    have jp : 1≤j := by obtain ⟨k,e⟩ := oddj; omega
    have jD : (j:ℝ)<caiLuLevel 14 N := lt_of_lt_of_le hd hD
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨jp,by exact_mod_cast (jD.trans_le bound).le⟩,oddj,jD⟩
  have eq (j : ℕ) (hj : j∈moduli N) : coprimeRowModel (rows N) (clippedLiRow N) j = mass N/j.totient := by
    unfold coprimeRowModel mass
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [if_pos (coprime_on_sieve_support (by omega : 1≤N) hz (Nat.mem_divisors.mp (mem_filter.mp hj).1).1 hv)]
  calc
    _ = ∑ j ∈ moduli N, |(tripleProgression N (3/11) j:ℝ)-coprimeRowModel (rows N) (clippedLiRow N) j| :=
      sum_congr rfl (fun j hj => by rw [eq j hj])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := H
    _ ≤ E*windowX N/(log N)^4 := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ lp.le comp 4)
    _ ≤ _ := by
      change 2*E/ε ≤ (log N)^2 at large
      have h := (div_le_iff₀ he).mp large
      field_simp [lp.ne']
      linarith only [h]

/-- A square-root mean suffices to remove the unsieved triple hypothesis.
The loss coefficient is four times the ordered triple volume. -/
theorem unconditional_triprime_loss (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ((roughTriples N (3/11)).card:ℝ) ≤
      (4*J+ε)*C₂*((N:ℝ)/(log N)^2) := by
  have cpos := twin_constant_pos
  have jp := tripleVolume_enclosure.1
  let f (d : ℝ) := (J/2+d)*(8*C₂+d)+d
  have cont : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have near := cont.tendsto.eventually_lt_const (show f 0 < (4*J+ε)*C₂ by dsimp [f]; nlinarith only [mul_pos he cpos])
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d := self_mem_nhdsWithin
  have close : ∀ᶠ d : ℝ in 𝓝[>] 0, f d < (4*J+ε)*C₂ := near.filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,small⟩ := (pos.and close).exists
  filter_upwards [eventual_mod4_li_mass d hd,upper_rosser hd,supported_error hd,upperLevel_gt_one,
    upperCut_le_half,eventually_ge_atTop (10:ℕ)] with N massbd poly rem Dgt cap hn
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have upper := triple_upper_of_progressions (3/11) (mass N) _ cap Dgt
  let P := rosserEval (oddPrimes (upperCut N)) primeDensity (upperCut N+1) true (upperLevel N)
  change P*log N ≤ 8*C₂+d at poly
  change mass N*log N/N ≤ J/2+d at massbd
  have b1 := (div_le_iff₀ np).mp massbd
  have b2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ lp).mpr poly) (mass_nonneg N)
  have b3 := mul_le_mul_of_nonneg_right ((le_div_iff₀ lp).mpr b1) (show 0≤(8*C₂+d)/log N by positivity)
  let U := (N:ℝ)/(log N)^2
  have up : 0≤U := by dsimp [U]; positivity
  change (↑(roughTriples N (3/11)).card:ℝ) ≤ mass N*P+_ at upper
  apply (upper.trans (_root_.add_le_add (b2.trans b3) rem)).trans
  calc
    _ = f d*U := by dsimp [f,U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le up

end Pure47

/-- The limiting lower-sieve coefficient minus the ordered triple loss,
with an arbitrary strict margin. -/
theorem rough_semiprime_3_11_below_margin (h : HasPrimeDistributionLevel (4/7)) {c : ℝ}
    (hc : c < (7/2)*log (23/21)-4*J) :
    ∀ᶠ N : ℕ in atTop, c*C₂*((N:ℝ)/(log N)^2) ≤ ((companions N 2 (3/11)).card:ℝ) := by
  exact Pure47.two_factors_below_margin h (by linarith) Pure47.unconditional_triprime_loss

/-- Prime distribution at level 4/7 is the only analytic hypothesis. -/
theorem rough_semiprime_3_11_one_two_hundredth (h : HasPrimeDistributionLevel (4/7)) :
    ∀ᶠ N : ℕ in atTop, (1/200:ℝ)*N/(log N)^2 ≤ ((companions N 2 (3/11)).card:ℝ) := by
  have b := Pure47.two_factors_below_margin h Pure47.four_sevenths_margin Pure47.unconditional_triprime_loss
  filter_upwards [b] with N H
  rw [mul_div_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right
    (show (1/200:ℝ) ≤ (3/250)*C₂ by linarith [twin_constant_lower]) (by positivity)) H

theorem rough_semiprime_3_11_of_prime_level_4_7 (h : HasPrimeDistributionLevel (4/7)) :
    ∀ᶠ N : ℕ in atTop, (1/1000:ℝ)*N/(log N)^2 ≤ ((companions N 2 (3/11)).card:ℝ) := by
  filter_upwards [rough_semiprime_3_11_one_two_hundredth h] with N H
  exact le_trans (by gcongr; norm_num) H

end
end Erdos287PrimeTheory
