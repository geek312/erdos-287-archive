import Erdos287PrimeTheory.ShiftedArcGeometry
import Erdos287PrimeTheory.ShiftedRamanujan
import Erdos287PrimeTheory.ShiftedLocalIntegral

/-! Uniform positivity of the restricted major-arc coefficient at odd shifts
in the central quarter of the dyadic interval. -/
open Finset Filter Real MeasureTheory
open scoped Classical BigOperators Topology
namespace Erdos287PrimeTheory.ShiftedPairVariance
noncomputable section

private theorem card_reducedIndices (M : ℕ) : (reducedIndices M).card ≤ M^2 := by
  rw [reducedIndices,card_sigma]
  calc
    _ ≤ ∑ _b ∈ Icc 1 M, M := sum_le_sum fun b hb =>
      (card_filter_le ..).trans ((card_range b).le.trans (mem_Icc.mp hb).2)
    _ = _ := by simp [sq]

private theorem summed_density (M : ℕ) (h : ℤ) (oh : Odd h) :
    ∑ u ∈ reducedIndices M, (Erdos287MajorArcs.wave (-(h:ℝ)) (center u) *
       (Erdos287MajorArcs.density u.1:ℂ) * (Erdos287MajorArcs.density (u.1/u.1.gcd 2):ℂ))
      = (SingularSeries.divisorSeries M h:ℂ) := by
  rw [← SingularSeries.ramanujan_density_sum M h oh,reducedIndices,sum_sigma]
  apply sum_congr rfl
  intro b _
  rw [TauCeti.ramanujanSum_def,sum_mul,sum_mul]
  apply sum_congr (filter_congr (fun i _ => Nat.coprime_comm))
  intro a _
  change Erdos287MajorArcs.wave (-(h:ℝ)) ((a:ℝ)/b) * _ * _ = Complex.exp _ * _ * _
  congr 2
  unfold Erdos287MajorArcs.wave
  congr 1
  push_cast
  ring

private theorem eventual_separation (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, let L := (log N)^B; let δ := L/N
      0 ≤ δ ∧ δ < 1/2 ∧ 2*δ*(⌊L⌋₊:ℝ)^2 < 1 := by
  have H := (isLittleO_log_rpow_rpow_atTop ((3*B:ℕ):ℝ) one_pos).bound (by norm_num : (0:ℝ)<1/4)
  have ninf := tendsto_natCast_atTop_atTop (R:=ℝ)
  have logtop := Real.tendsto_log_atTop.comp ninf
  filter_upwards [ninf.eventually H,logtop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N h hl hn
  intro L δ
  change 1 ≤ log (N:ℝ) at hl
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have L1 : 1 ≤ L := one_le_pow₀ hl
  have cap : L^3 ≤ (1/4)*(N:ℝ) := by
    change ((Real.log (N:ℝ))^B)^3 ≤ _
    rw [← pow_mul,mul_comm B]
    simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith : 0≤log (N:ℝ)) _),
       abs_of_nonneg np.le] using h
  have floor := Nat.floor_le (show 0 ≤ L by linarith)
  have p2 : 1 ≤ L^2 := one_le_pow₀ L1
  have cubic : L ≤ L^3 := by nlinarith only [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ L)]
  refine ⟨div_nonneg (by linarith) np.le, (div_lt_iff₀ np).mpr (by linarith),?_⟩
  change 2*(L/N)*(⌊L⌋₊:ℝ)^2 < 1
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_one np]
  have e := pow_le_pow_left₀ (Nat.cast_nonneg (⌊L⌋₊)) floor 2
  nlinarith only [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 2*L),cap,np]

theorem eventually_majorArc_lower (B : ℕ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℤ, Odd h → |(h:ℝ)| ≤ (N:ℝ)/4 →
      (N:ℝ)/3 ≤ (MajorArcMainTerm N (majorArcs N B) h).re := by
  have ninf := tendsto_natCast_atTop_atTop (R:=ℝ)
  have logtop := Real.tendsto_log_atTop.comp ninf
  have linf := (tendsto_pow_atTop (Nat.ne_of_gt hB)).comp logtop
  filter_upwards [eventual_shifted_arc_integral B,eventual_separation B,
    linf.eventually Archimedean.uniform_truncated_lower,linf.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with N localApprox sep overlap Ltwo Npos
  let L := (Real.log N)^B
  let δ := L/N
  let M := ⌊L⌋₊
  have np : 0<(N:ℝ) := by exact_mod_cast Npos
  change 2≤L at Ltwo
  have cap : (M:ℝ) ≤ L := Nat.floor_le (by linarith)
  have m2 : 2≤M := Nat.le_floor (by simpa using Ltwo : (2:ℝ)≤L)
  obtain ⟨hd,small,separated⟩ := sep
  intro h oh band
  let J := (N:ℂ)*Archimedean.truncated L ((h:ℝ)/N)
  let w := fun u : (Σ _ : ℕ, ℕ) => (Erdos287MajorArcs.wave (-(h:ℝ)) (center u) *
    (Erdos287MajorArcs.density u.1:ℂ) * (Erdos287MajorArcs.density (u.1/u.1.gcd 2):ℂ))
  let term := fun u : (Σ _ : ℕ, ℕ) => ∫ β in Set.Icc (-δ) δ, shiftedIntegrand N h (((center u+β):ℝ):Circle₁)
  have approx (u : Σ _ : ℕ, ℕ) (hu : u ∈ reducedIndices M) :
      ‖term u - w u*J‖ ≤ (N:ℝ)/(100*(1+L)^2) := by
    obtain ⟨hb,ha⟩ := mem_sigma.mp hu
    exact localApprox u.2 u.1 (mem_Icc.mp hb).1 ((by exact_mod_cast (mem_Icc.mp hb).2 :
      (u.1:ℝ)≤M).trans cap) (mem_filter.mp ha).2 h
  have E := (norm_sum_le (reducedIndices M) (fun u => term u-w u*J)).trans (sum_le_sum approx)
  rw [sum_sub_distrib, ← sum_mul, summed_density M h oh] at E
  have total := majorCoeff_sum_arcs N B h L δ rfl rfl hd small separated
  change MajorArcMainTerm N (majorArcs N B) h = ∑ u ∈ reducedIndices M, term u at total
  rw [← total] at E
  have card : ((reducedIndices M).card:ℝ) ≤ (1+L)^2 := calc
    _ ≤ (M:ℝ)^2 := by exact_mod_cast card_reducedIndices M
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg M) (by linarith) 2
  have err : ‖MajorArcMainTerm N (majorArcs N B) h - (SingularSeries.divisorSeries M h:ℂ)*J‖ ≤ (N:ℝ)/100 := by
    apply E.trans
    simp only [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (1+L)^2*((N:ℝ)/(100*(1+L)^2)) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by field_simp [show 1+L ≠ 0 by linarith]
  have oj : 1/3 ≤ (Archimedean.truncated L ((h:ℝ)/N)).re :=
    overlap _ (by rw [abs_div,abs_of_pos np,div_le_iff₀ np]; linarith only [band])
  have ser := SingularSeries.divisorSeries_lower m2 h
  have e := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans err)
  change -((MajorArcMainTerm N (majorArcs N B) h - (SingularSeries.divisorSeries M h:ℂ)*J).re) ≤ _ at e
  simp only [J,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at e
  have pos : 0 ≤ (Archimedean.truncated L ((h:ℝ)/N)).re := by linarith
  have prod := mul_le_mul ser oj (by norm_num : (0:ℝ)≤1/3) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left prod np.le,e,np]

end
end Erdos287PrimeTheory.ShiftedPairVariance
