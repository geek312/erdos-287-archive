import ChenTheorem.Lemma8.PrimePairAbel
import Erdos287PrimeTheory.Sieve.ChenLossNormalization

/-! The dyadic logarithmic-integral mass in the switched Chen estimate. -/
open Filter Finset Real
open scoped Classical Topology Interval
namespace Erdos287PrimeTheory.Chen
noncomputable section

/-- Li(2N/(rs)) - Li(N/(rs)) for the unsorted third prime. -/
def switchLiRow (N : ℕ) (q : ℕ × ℕ) : ℝ :=
  ∫ u in (N:ℝ)/((q.1:ℝ)*q.2)..(2*(N:ℝ))/((q.1:ℝ)*q.2), 1/Real.log u

theorem switchedCoefficient_eq_twice_single :
    switchedCoefficient = 2 * _root_.Chen.equation24Integral := by
  unfold switchedCoefficient _root_.Chen.equation24Integral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have h := _root_.Chen.normalized_inner_integral ht.1 ht.2
  calc
    _ = ∫ s in (1/3:ℝ)..(1-t)/2, (2/t)*_root_.Chen.normalizedInnerKernel t s := by
      apply intervalIntegral.integral_congr
      intro s _
      unfold _root_.Chen.normalizedInnerKernel
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,h]
      simp only [div_eq_mul_inv,mul_inv]
      ring

private theorem log_upper_third {X r s : ℝ} (hX : 0 < X) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ X^(1/3:ℝ)) (hs' : s ≤ (X/r)^(1/2:ℝ)) :
    log X / 3 ≤ log (X/(r*s)) := by
  have R := log_le_log hr hr'
  have S := log_le_log hs hs'
  rw [log_rpow hX] at R
  rw [log_rpow (div_pos hX hr),log_div hX.ne' hr.ne'] at S
  rw [log_div hX.ne' (mul_pos hr hs).ne',log_mul hr.ne' hs.ne']
  linarith

private theorem li_row_compare {N : ℕ} {q : ℕ × ℕ} (hN : 1 < N) {η : ℝ} (hη : 0 < η)
    (hL : 3 * (1+η)*log 2 < η*log (2*(N:ℝ)))
    (hq : q ∈ _root_.Chen.chenPairs (2*N)) :
    0 ≤ switchLiRow N q ∧ switchLiRow N q ≤
      ((1+η)*N) * (((q.1:ℝ)*q.2)*log ((2*(N:ℝ))/((q.1:ℝ)*q.2)))⁻¹ := by
  let a : ℝ := (q.1:ℝ)*q.2
  let b : ℝ := (2*(N:ℝ))/a
  let c : ℝ := (N:ℝ)/a
  obtain ⟨hr,hs,_,hru,_,hsu⟩ := (mem_filter.mp hq).2
  push_cast at hru hsu
  have hNr : 1 < (N:ℝ) := by exact_mod_cast hN
  have hr0 : (0:ℝ)<q.1 := by exact_mod_cast hr.pos
  have hs0 : (0:ℝ)<q.2 := by exact_mod_cast hs.pos
  have ha : 0<a := mul_pos hr0 hs0
  have hc : 0<c := div_pos (by linarith) ha
  have hb : 0<b := div_pos (by linarith) ha
  have hb' : b=2*c := by dsimp [b,c]; ring
  have hcb : c≤b := by rw [hb']; linarith
  have lg := log_upper_third (by linarith : 0 < 2*(N:ℝ)) hr0 hs0 hru hsu
  change log (2*(N:ℝ))/3 ≤ log b at lg
  have hlogc : log c=log b-log 2 := by rw [hb',log_mul (by norm_num : (2:ℝ)≠0) hc.ne']; ring
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hpre : (1+η)*log 2 < η*log b := by nlinarith only [hL,mul_le_mul_of_nonneg_left lg hη.le]
  have hbc : log b ≤ (1+η)*log c := by rw [hlogc]; nlinarith only [hpre]
  have hlogb : 0 < log b := (div_pos (log_pos (by linarith : 1 < 2*(N:ℝ))) (by norm_num)).trans_le lg
  have hlogcp : 0 < log c := pos_of_mul_pos_right (hlogb.trans_le hbc) (by linarith : 0 ≤ 1+η)
  have hpoint : ∀ u ∈ Set.Icc c b, 0 < log u := fun u hu => hlogcp.trans_le (log_le_log hc hu.1)
  change 0 ≤ (∫ u in c..b, 1/log u) ∧ _
  constructor
  · exact intervalIntegral.integral_nonneg hcb (fun u hu => (one_div_pos.mpr (hpoint u hu)).le)
  · change (∫ u in c..b, 1/log u) ≤ ((1+η)*N) * (a*log b)⁻¹
    have hcont : ContinuousOn (fun u : ℝ => 1/log u) (Set.Icc c b) := by
      exact continuousOn_const.div (continuousOn_id.log (fun u hu => (hc.trans_le hu.1).ne'))
        (fun u hu => (hpoint u hu).ne')
    have hbnd : 1/log c ≤ (1+η)/log b :=
      (div_le_div_iff₀ hlogcp hlogb).mpr (by simpa using hbc)
    calc
      _ ≤ ∫ _ in c..b, (1+η)/log b := by
        apply intervalIntegral.integral_mono_on hcb
          ((Set.uIcc_of_le hcb ▸ hcont).intervalIntegrable) intervalIntegrable_const
        intro u hu
        exact (one_div_le_one_div_of_le hlogcp (log_le_log hc hu.1)).trans hbnd
      _ = _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul,hb']
        dsimp [c]
        simp only [div_eq_mul_inv,mul_inv]
        ring

/-- Uniform Li row estimate on the triangular prime-pair support. -/
theorem eventually_switch_li_rows (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ _root_.Chen.chenPairs (2*N),
      0 ≤ switchLiRow N q ∧ switchLiRow N q ≤
        ((1+η)*N)*(((q.1:ℝ)*q.2)*log ((2*(N:ℝ))/((q.1:ℝ)*q.2)))⁻¹ := by
  have hl := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hbig := (hl.const_mul_atTop hη).eventually_gt_atTop (3*(1+η)*log 2)
  filter_upwards [hbig,eventually_gt_atTop (1:ℕ)] with N hlN hN q hq
  exact li_row_compare hN hη hlN hq

/-- The dyadic Li mass, in the normalization used by the affine upper sieve. -/
theorem eventually_switched_li_mass (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ((∑ q ∈ _root_.Chen.chenPairs (2*N), switchLiRow N q)/2)*log N/N
        ≤ switchedCoefficient/4+ε := by
  let I := _root_.Chen.equation24Integral
  have hc : ContinuousAt (fun d : ℝ => (1+d)*(I+d)/2) 0 := by fun_prop
  have hlim : ∀ᶠ d : ℝ in 𝓝[>] 0, (1+d)*(I+d)/2 < I/2+ε :=
    (hc.tendsto.eventually (gt_mem_nhds (by simpa using hε : (1+0)*(I+0)/2 < I/2+ε))).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and hlim).exists
  have hx : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun N => by dsimp; omega) tendsto_id
  have hab := hx.eventually (_root_.Chen.eventually_chenPairs_kernel_le_integral_add d hd)
  filter_upwards [hab,eventually_switch_li_rows d hd,eventually_gt_atTop (1:ℕ)] with N hpair hrow hN
  let P := _root_.Chen.chenPairs (2*N)
  let K := fun q : ℕ × ℕ => (((q.1:ℝ)*q.2)*log ((2*(N:ℝ))/((q.1:ℝ)*q.2)))⁻¹
  let S := ∑ q ∈ P, switchLiRow N q
  have hNr : 1 < (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hX : 1 < 2*(N:ℝ) := by linarith
  have hLX := log_pos hX
  have hK : (∑ q ∈ P, K q) ≤ (I+d)/log (2*(N:ℝ)) := by
    simpa only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat] using hpair
  have hS : S ≤ ((1+d)*N)*(∑ q ∈ P, K q) := by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun q hq => (hrow q hq).2)
  have hS0 : 0 ≤ S := sum_nonneg fun q hq => (hrow q hq).1
  have hln := log_le_log hN0 (by linarith : (N:ℝ) ≤ 2*N)
  have hSL : S*log N ≤ ((1+d)*N)*(I+d) := calc
    _ ≤ S*log (2*N) := mul_le_mul_of_nonneg_left hln hS0
    _ ≤ (((1+d)*N)*((I+d)/log (2*N)))*log (2*N) :=
      mul_le_mul_of_nonneg_right
        (hS.trans (mul_le_mul_of_nonneg_left hK (by positivity))) hLX.le
    _ = _ := by rw [mul_assoc,div_mul_cancel₀ _ hLX.ne']
  change (S/2)*log N/N ≤ _
  calc
    _ = (S*log N)/(2*N) := by ring
    _ ≤ (((1+d)*N)*(I+d))/(2*N) :=
      (div_le_div_iff_of_pos_right (by positivity : 0 < 2*(N:ℝ))).2 hSL
    _ = (1+d)*(I+d)/2 := by field_simp
    _ ≤ _ := by rw [switchedCoefficient_eq_twice_single]; dsimp only [I] at hd'; linarith

/-- Any family of clipped rows bounded by the full Li intervals has the same
normalized upper bound. -/
theorem eventually_switched_mass_of_row_majorant
    (P : ℕ → Finset (ℕ × ℕ)) (m : ℕ → ℕ × ℕ → ℝ)
    (hs : ∀ᶠ N : ℕ in atTop, P N ⊆ _root_.Chen.chenPairs (2*N))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ q ∈ P N, m N q ≤ switchLiRow N q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((∑ q ∈ P N, m N q)/2)*log N/N ≤ switchedCoefficient/4+ε := by
  filter_upwards [hs,hm,eventually_switch_li_rows 1 zero_lt_one,
    eventually_switched_li_mass ε hε,eventually_ge_atTop (1:ℕ)] with N hp hrow hpos hbound hN
  have hS : (∑ q ∈ P N, m N q) ≤ ∑ q ∈ _root_.Chen.chenPairs (2*N), switchLiRow N q :=
    (sum_le_sum hrow).trans (sum_le_sum_of_subset_of_nonneg hp (fun q hq _ => (hpos q hq).1))
  have hL := log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))
  exact le_trans (by gcongr) hbound

#print axioms switchedCoefficient_eq_twice_single
#print axioms eventually_switched_li_mass
#print axioms eventually_switched_mass_of_row_majorant

end
end Erdos287PrimeTheory.Chen
