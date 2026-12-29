import Erdos287PrimeTheory.Vendor.Medium
import Erdos287PrimeTheory.DivisorSplit

/-! Conditional Möbius duality for the dyadic prime-pair weight.

The finite discrepancy, arithmetic main term, and divisor split come from the
project's short- and medium-divisor reductions. The cutoff estimate below extends
their polynomial-cutoff proof by allowing separate distribution and sieve exponents.
-/

open Filter Finset
open scoped Topology Classical
namespace Erdos287PrimeTheory
open Erdos287Medium Erdos287MediumDistribution Erdos287ShortArithmetic
open Erdos287SquareDivisors Erdos287MajorArcs
noncomputable section

/-- Elliott–Halberstam for logarithmically weighted primes, at every exponent
strictly below the specified level. Both the constant and the threshold are
uniform in the choice of a reduced residue class for each modulus. -/
def HasPrimeDistributionLevel (θ : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < θ → ∀ A : ℕ, 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ a : ℕ → ℕ,
      (∀ b : ℕ, 1 ≤ b → a b < b ∧ (a b).Coprime b) →
      (∑ b ∈ Icc 1 ⌊x^β⌋₊, |primeWeight x b (a b)-x/b.totient|) ≤ C*x/(Real.log x)^A

/-- A uniform prefix estimate at a larger exponent controls both dyadic endpoints. -/
theorem dyadic_mean_of_level {θ β γ : ℝ} (eh : HasPrimeDistributionLevel θ) (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < θ) (A : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ b ∈ Icc 1 ⌊(N:ℝ)^β⌋₊, errorAP N b ≤ C*N/(Real.log N)^A := by
  let a (b : ℕ) := if Odd b then inverseTwo b else 1
  have ha (b : ℕ) (hb : 1 ≤ b) : a b < b ∧ (a b).Coprime b := by
    by_cases ho : Odd b
    · obtain ⟨_,hc,hr⟩ := inverseTwo_class (q:=1) ho (by decide)
      simpa [a,ho] using And.intro hr hc
    · have hne : b ≠ 1 := fun he => ho (he ▸ odd_one)
      simp [a,ho,show 1 < b by omega]
  obtain ⟨C,hC,HH⟩ := eh γ (hβ.trans hβγ) hγ A hA
  have H := HH.mono (fun x hx => hx a ha)
  refine ⟨C+C*2^A,by positivity,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hhalf := hNat.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hcut := ((tendsto_rpow_atTop (sub_pos.mpr hβγ)).comp hNat).eventually_ge_atTop
    ((2:ℝ)^γ)
  filter_upwards [hNat.eventually H,hhalf.eventually H,hcut,eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (2*Real.log 2)] with N hu hl hz hn hln
  change (2:ℝ)^γ ≤ (N:ℝ)^(γ-β) at hz
  change 2*Real.log 2 ≤ Real.log (N:ℝ) at hln
  let Q := ⌊(N:ℝ)^β⌋₊
  let E (x : ℝ) (b : ℕ) := |primeWeight x b (a b)-x/b.totient|
  have hnpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  have hlpos : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hqhalf : (N:ℝ)^β ≤ ((N:ℝ)/2)^γ := by
    rw [Real.div_rpow hnpos.le (by norm_num)]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (N:ℝ)^β*(N:ℝ)^(γ-β) := by gcongr
      _ = _ := by rw [← Real.rpow_add hnpos]; congr 1; ring
  have hsub (x : ℝ) (hx : (N:ℝ)^β ≤ x^γ) :
      (∑ b ∈ Icc 1 Q, E x b) ≤ ∑ b ∈ Icc 1 ⌊x^γ⌋₊, E x b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hx))
      (fun b _ _ => abs_nonneg _)
  have htop := (hsub N (hqhalf.trans (Real.rpow_le_rpow (by positivity)
    (by linarith : (N:ℝ)/2 ≤ N) (hβ.trans hβγ).le))).trans hu
  have hbot := (hsub ((N:ℝ)/2) hqhalf).trans hl
  have hlog : Real.log (N:ℝ)/2 ≤ Real.log ((N:ℝ)/2) := by
    rw [Real.log_div hnpos.ne' (by norm_num)]
    linarith
  have hscale : C*((N:ℝ)/2)/(Real.log ((N:ℝ)/2))^A ≤ (C*2^A)*N/(Real.log N)^A := by
    calc
      _ ≤ C*(N:ℝ)/(Real.log (N:ℝ)/2)^A := by gcongr; linarith
      _ = _ := by rw [div_pow]; field_simp
  have hp (b : ℕ) : errorAP N b ≤ E N b + E ((N:ℝ)/2) b := by
    by_cases ho : Odd b
    · simp only [errorAP,ho,if_true,progressionMass_dyadic ho,E,a]
      calc
        _ = |(primeWeight N b (inverseTwo b)-(N:ℝ)/b.totient)-
              (primeWeight ((N:ℝ)/2) b (inverseTwo b)-((N:ℝ)/2)/b.totient)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    · simp only [errorAP,if_neg ho,E]
      positivity
  calc
    _ ≤ ∑ b ∈ Icc 1 Q, (E N b+E ((N:ℝ)/2) b) := Finset.sum_le_sum (fun b _ => hp b)
    _ ≤ C*N/(Real.log N)^A+(C*2^A)*N/(Real.log N)^A := by
      rw [Finset.sum_add_distrib]
      exact add_le_add htop (hbot.trans hscale)
    _ = _ := by ring


private lemma eventual_log_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^40 ≤ (N:ℝ)^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop 40 hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.bound (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (1:ℕ)] with N hN hn
  change ‖(Real.log (N:ℝ))^(40:ℝ)‖ ≤ 1*‖(N:ℝ)^ε‖ at hN
  rw [show (40:ℝ)=((40:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hN
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤N)) 40),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),one_mul] using hN

private theorem scaled_error {σ ε : ℝ} (hσ : σ ≤ 1) (hε : ε ≤ 1) (N : ℕ) (hN : 1 ≤ N) (X : ℝ) (hX : 0 ≤ X) (hxmax : X ≤ (N:ℝ)^σ) (C : ℝ) (hC : 0<C)
    (hlog : 2 ≤ Real.log N) (hpower : (Real.log N)^40 ≤ (N:ℝ)^ε)
    (hbv : (∑ b ∈ Icc 1 ⌊(N:ℝ)^(σ+ε)⌋₊, errorAP N b) ≤ C*N/(Real.log N)^62) :
    |below N X/(N:ℝ)-arithmeticMain ⌊X⌋₊/2| ≤
      (C+96*tailConstant)/Real.log N := by
  let L := Real.log (N:ℝ)
  let D := ⌊X⌋₊
  let t := ⌊L⌋₊
  let R := t^20
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hL : 0<L := by dsimp [L]; linarith
  have ht : (t:ℝ) ≤ L := Nat.floor_le hL.le
  have hdown : L/2 ≤ (t:ℝ) := by
    have hh := Nat.lt_floor_add_one L
    change L < (t:ℝ)+1 at hh
    change 2 ≤ L at hlog
    linarith
  have htpos : 0<t := Nat.floor_pos.mpr (by dsimp [L]; linarith)
  have hRpos : 0<R := pow_pos htpos _
  have hD : (D:ℝ) ≤ X := Nat.floor_le hX
  have hDN : D ≤ N := by
    have hh : X ≤ (N:ℝ) := by
      calc
        X ≤ (N:ℝ)^(1:ℝ) := hxmax.trans (Real.rpow_le_rpow_of_exponent_le h1 hσ)
        _ = _ := Real.rpow_one _
    exact_mod_cast hD.trans hh
  have hRc : (R:ℝ) = (t:ℝ)^20 := by simp [R]
  have hR2 : (R:ℝ)^2 ≤ L^40 := by
    rw [hRc,← pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg t) ht 40
  have hR3 : (R:ℝ)^3 ≤ L^60 := by
    rw [hRc,← pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg t) ht 60
  have hroot : R ≤ Nat.sqrt (2*N) := by
    apply Nat.le_sqrt.mpr
    have hh : (N:ℝ)^ε ≤ N := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le h1 hε)
    have hz := (hR2.trans hpower).trans hh
    have hnat : R^2 ≤ N := by exact_mod_cast hz
    rw [← sq]
    omega
  have hQ : D*R^2 ≤ ⌊(N:ℝ)^(σ+ε)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    calc
      _ ≤ (N:ℝ)^σ*(N:ℝ)^ε := mul_le_mul (hD.trans hxmax) (hR2.trans hpower) (by positivity) (by positivity)
      _ = _ := (Real.rpow_add hn _ _).symm
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ)
    (fun b _ _ => errorAP_nonneg N b)).trans hbv
  have hRp : (R:ℝ)^(1/5:ℝ) = (t:ℝ)^4 := by
    rw [hRc,← Real.rpow_natCast (t:ℝ) 20,← Real.rpow_mul (Nat.cast_nonneg t)]
    norm_num
  have hden : (L/2)^4 ≤ (R:ℝ)^(1/5:ℝ) := by
    rw [hRp]
    exact pow_le_pow_left₀ (by positivity) hdown 4
  have hT : 0 ≤ tailConstant := mul_nonneg Erdos287DivisorTail.cost_pos.le
    (tsum_nonneg (fun r : ℕ => by positivity))
  have hH : (harmonic D:ℝ) ≤ 2*L :=
    OAI.LargePrimeGaps.harmonic_le_twice_log hDN (by linarith)
  have hH0 : 0 ≤ (harmonic D:ℝ) := by
    rcases eq_or_ne D 0 with he | he
    · simp [he]
    · exact_mod_cast (harmonic_pos he).le
  have hcost : largeCost N D ≤ 6*N*L^2 := by
    change 2*(N:ℝ)*L*(harmonic D:ℝ)+(N:ℝ)/2*(harmonic D:ℝ)^2 ≤ _
    calc
      _ ≤ 2*(N:ℝ)*L*(2*L)+(N:ℝ)/2*(2*L)^2 := by gcongr
      _ = _ := by ring
  have hsmall : (R:ℝ)^3*(∑ b ∈ Icc 1 (D*R^2),errorAP N b) ≤ C*N/L^2 := by
    calc
      _ ≤ L^60*(C*N/L^62) := mul_le_mul hR3 hsum
        (Finset.sum_nonneg fun b _ => errorAP_nonneg N b) (by positivity)
      _ = _ := by field_simp [hL.ne']
  have hlarge : largeCost N D*tailConstant/(R:ℝ)^(1/5:ℝ) ≤ 96*tailConstant*N/L^2 := by
    calc
      _ ≤ (6*N*L^2)*tailConstant/(L/2)^4 := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hcost hT) (by positivity) hden
      _ = _ := by field_simp [hL.ne']; ring
  have hfinite := (averaged_finite N D R hN hRpos hroot).trans (add_le_add hsmall hlarge)
  have hraw := (discrepancy N X hX hDN).trans (mul_le_mul_of_nonneg_left hfinite hL.le)
  have hscaled : |below N X/(N:ℝ)-arithmeticMain D/2| =
      |below N X-(N:ℝ)/2*arithmeticMain D|/N := by
    rw [← abs_of_pos hn,← abs_div]
    congr 1
    rw [abs_of_pos hn]
    field_simp
  rw [hscaled]
  calc
    _ ≤ (L*(C*N/L^2+96*tailConstant*N/L^2))/N := div_le_div_of_nonneg_right hraw hn.le
    _ = _ := by change _ = (C+96*tailConstant)/L; field_simp [hL.ne',hn.ne']

theorem cutoff_error_of_distribution {θ σ ε γ : ℝ} (eh : HasPrimeDistributionLevel θ)
    (hσ : σ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ : 0 < σ+ε) (hβγ : σ+ε < γ) (hγ : γ < θ) (X : ℕ → ℝ)
    (hX : ∀ᶠ N : ℕ in atTop, 0 ≤ X N ∧ X N ≤ (N:ℝ)^σ) :
    Tendsto (fun N : ℕ => below N (X N)/N-arithmeticMain ⌊X N⌋₊/2) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := dyadic_mean_of_level eh hβ hβγ hγ 62 (by decide)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun N : ℕ => (C+96*tailConstant)/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [H,eventual_log_bound hε,eventually_ge_atTop (1:ℕ),
    hlog.eventually_ge_atTop 2,hX] with N hBV hp hn hl hx
  exact scaled_error hσ hε1 N hn (X N) hx.1 hx.2 C hC hl hp hBV

/-- The polynomial short-divisor sum, with its Hardy–Littlewood normalization. -/
theorem short_cutoff_limit_of_eh {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (eh : HasPrimeDistributionLevel (1/2+δ)) :
    Tendsto (fun N : ℕ => below N ((N:ℝ)^(1/2+δ/2))/N)
      atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) := by
  let σ : ℝ := 1/2+δ/2
  let ε : ℝ := δ/4
  let γ : ℝ := 1/2+7*δ/8
  have hs : 0 < σ := by dsimp [σ]; linarith
  have he := cutoff_error_of_distribution (σ := σ) (ε := ε) (γ := γ) eh
    (by dsimp [σ]; linarith) (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
    (by dsimp [σ,ε]; linarith) (by dsimp [σ,ε,γ]; linarith) (by dsimp [γ]; linarith)
    (fun N : ℕ => (N:ℝ)^σ) (Eventually.of_forall (fun N => ⟨by positivity, le_rfl⟩))
  have ha := arithmetic_main_limit
    (Erdos287Mobius.v_zero_limit OAI.LargePrimeGaps.bombieriVinogradov)
    (Erdos287Mobius.v_one_limit OAI.LargePrimeGaps.bombieriVinogradov)
  have hu : Tendsto (fun N : ℕ => ⌊(N:ℝ)^σ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hs).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [Function.comp_def, Pi.add_apply, sub_add_cancel, zero_add, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    using he.add ((ha.comp hu).div_const (2 : ℝ))

/-- Prime-pair correlation on the same dyadic block as the registry reduction. -/
def primePairWeight (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc N (2*N)).filter Nat.Prime, ∑ q ∈ (Icc 1 N).filter Nat.Prime,
    if p+1 = 2*q then Real.log p * Real.log q else 0

private def twistBand (N : ℕ) : Finset ℕ :=
  ((Icc 1 N).filter Nat.Prime).filter (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1))

/-- The bound on the complementary divisor is moving: in addition to the
outer cap `K`, a divisor must satisfy `k*(2*N/K) < m` with `m = 2*q-1`. -/
def TwistedShortDivisorSum (N : ℕ) (K : ℝ) : ℝ :=
  ∑ q ∈ twistBand N, Real.log q *
    ((ArithmeticFunction.moebius (2*q-1):ℝ) *
      ∑ k ∈ (2*q-1).divisors.filter (fun k : ℕ =>
        (k:ℝ) < K ∧ (k:ℝ)*(2*(N:ℝ)/K) < ((2*q-1:ℕ):ℝ)),
        (ArithmeticFunction.moebius k:ℝ)*Real.log ((2*q-1)/k : ℕ))

private lemma complement_sign {m k : ℕ} (hs : Squarefree m) (hk : k ∣ m) :
    (ArithmeticFunction.moebius (m/k) : ℝ) =
      (ArithmeticFunction.moebius m : ℝ)*(ArithmeticFunction.moebius k : ℝ) := by
  have hprod := Nat.div_mul_cancel hk
  have hcop := Nat.coprime_of_squarefree_mul (hprod.symm ▸ hs : Squarefree ((m/k)*k))
  have hmob := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hprod] at hmob
  have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hk)
  have h : ArithmeticFunction.moebius (m/k) =
      ArithmeticFunction.moebius m * ArithmeticFunction.moebius k := by
    rw [hmob, mul_assoc, ← sq, hsq, mul_one]
  exact_mod_cast h

private lemma complement_sum {m : ℕ} {y K : ℝ} (hs : Squarefree m)
    (hy : 0 < y) (hm : (m:ℝ) ≤ K*y) :
    (∑ d ∈ m.divisors.filter (fun d : ℕ => y < (d:ℝ)), coeff d) =
    -((ArithmeticFunction.moebius m:ℝ) *
      ∑ k ∈ m.divisors.filter (fun k : ℕ => (k:ℝ) < K ∧ (k:ℝ)*y < m),
        (ArithmeticFunction.moebius k:ℝ)*Real.log (m/k : ℕ)) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Nat.sum_div_divisors m (fun d : ℕ => if y < (d:ℝ) then coeff d else 0)]
  apply Finset.sum_congr rfl
  intro k hk
  have hd := (Nat.mem_divisors.mp hk).1
  have hkp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_mem_divisors hk
  have hprod : ((m/k : ℕ):ℝ)*(k:ℝ) = m := by exact_mod_cast Nat.div_mul_cancel hd
  have hiff : y < ((m/k:ℕ):ℝ) ↔ (k:ℝ) < K ∧ (k:ℝ)*y < m := by
    constructor
    · intro h
      have h' := mul_lt_mul_of_pos_right h hkp
      rw [hprod, mul_comm y] at h'
      exact ⟨(lt_of_mul_lt_mul_right (h'.trans_le hm) hy.le), h'⟩
    · rintro ⟨_,h⟩
      exact lt_of_mul_lt_mul_right (by rwa [mul_comm y, hprod]) hkp.le
  by_cases h : y < ((m/k:ℕ):ℝ)
  · simp only [if_pos h, if_pos (hiff.mp h), coeff, complement_sign hs hd]
    ring
  · simp only [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), mul_zero, neg_zero]

/-- Exact finite form of the duality before passage to a limit. -/
theorem primePairWeight_add_twist (N : ℕ) {y K : ℝ} (hy : 0 < y) (hK : 0 < K)
    (hprod : K*y = 2*(N:ℝ)) :
    primePairWeight N + TwistedShortDivisorSum N K = below N y := by
  have hdiv : 2*(N:ℝ)/K = y := (div_eq_iff hK.ne').mpr (by rw [mul_comm y K, hprod])
  unfold primePairWeight TwistedShortDivisorSum below twistBand
  rw [OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.diagonal,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hmem := Finset.mem_filter.mp hq
  have hqN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).2
  have hm : (((2*q-1):ℕ):ℝ) ≤ K*y := by
    rw [hprod]
    exact_mod_cast (show 2*q-1 ≤ 2*N by omega)
  have hc := complement_sum hmem.2.2 hy hm
  have hd := OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.divisor_split (2*q-1) y
  simp only [coeff] at hc ⊢
  rw [← hd, hc, hdiv]
  ring

/-- Under distribution at level `1/2+δ`, the normalized prime-pair correlation
minus `C₂` is the negative normalized short-divisor twist up to a null sequence. -/
theorem short_divisor_duality_of_eh {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (eh : HasPrimeDistributionLevel (1/2+δ)) :
    Tendsto (fun N : ℕ => primePairWeight N/N - ErdosSeriesLimit.twinPrimeConstant +
      TwistedShortDivisorSum N (2*(N:ℝ)^(1/2-δ/2))/N) atTop (𝓝 0) := by
  have h := (short_cutoff_limit_of_eh hδ hδ' eh).sub_const ErdosSeriesLimit.twinPrimeConstant
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have he := primePairWeight_add_twist N (y:=(N:ℝ)^(1/2+δ/2))
    (K:=2*(N:ℝ)^(1/2-δ/2)) (by positivity) (by positivity)
    (by rw [mul_assoc, ← Real.rpow_add hp, show (1/2-δ/2)+(1/2+δ/2) = (1:ℝ) by ring, Real.rpow_one])
  rw [← he, add_div]
  ring

private theorem prime_window_of_pos {N : ℕ} (hN : 0 < primePairWeight N) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2*N ∧ ((p+1)/2).Prime := by
  by_contra h
  apply (ne_of_gt hN)
  unfold primePairWeight
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  apply if_neg
  intro he
  have hpp := (Finset.mem_filter.mp hp).2
  have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  exact h ⟨p,hpp,hb.1,hb.2,(by rw [he]; simpa using (Finset.mem_filter.mp hq).2)⟩

/-- The strict twist bound has a uniform margin below `C₂`, as in a strict
limsup hypothesis. Its conjunction with EH implies the registry conjecture. -/
theorem prime_conjecture_of_eh_and_twist {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (eh : HasPrimeDistributionLevel (1/2+δ))
    (ht : ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      TwistedShortDivisorSum N (2*(N:ℝ)^(1/2-δ/2))/N ≤ ErdosSeriesLimit.twinPrimeConstant-η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2*N ∧ ((p+1)/2).Prime := by
  obtain ⟨η,hη,ht⟩ := ht
  have h := short_divisor_duality_of_eh hδ hδ' eh
  apply eventually_atTop.mp
  filter_upwards [ht,h.eventually (eventually_gt_nhds (neg_lt_zero.mpr hη))] with N hb hn
  apply prime_window_of_pos
  have H : 0 < primePairWeight N / N := by linarith
  exact pos_of_mul_pos_left (by simpa only [div_eq_mul_inv] using H) (by positivity)

end
end Erdos287PrimeTheory
#print axioms Erdos287PrimeTheory.short_divisor_duality_of_eh
#print axioms Erdos287PrimeTheory.prime_conjecture_of_eh_and_twist
