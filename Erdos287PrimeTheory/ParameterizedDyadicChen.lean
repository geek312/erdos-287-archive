import Erdos287PrimeTheory.Sieve.RoughParameters
import Erdos287PrimeTheory.Sieve.ContinuousRosser
import Erdos287PrimeTheory.SwitchedAsymptotic
import Erdos287PrimeTheory.ParameterizedChenModel

/-! Strict roughness on every dyadic prime window under a distribution level.
A positive Rosser lower bound is available whenever twice the roughness
exponent is strictly below the level. The companion then has at most two
prime factors as soon as the roughness reaches the cube root. -/

open Finset Filter Chen.LinearSieve
open scoped Classical Topology

namespace Erdos287PrimeTheory.ParameterizedChen
open RoughSieve ContinuousRosser
noncomputable section

/-- The prime divisors are counted with multiplicity in the length bound. -/
def companions (N k : ℕ) (α : ℝ) : Finset ℕ :=
  (Ioc (N/2) N).filter (fun q => q.Prime ∧ (2*q-1).primeFactorsList.length ≤ k ∧
    ∀ p : ℕ, p.Prime → p ∣ 2*q-1 → (2*(N:ℝ))^α < p)

def cutoff (α : ℝ) (N : ℕ) : ℕ := ⌊(2*(N:ℝ))^α⌋₊

theorem level_error {θ β η : ℝ} (level : HasPrimeDistributionLevel θ)
    (hβ : 0 < β) (ht : β < θ) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (∑ d ∈ Icc 1 ⌊(N:ℝ)^β⌋₊, Erdos287Medium.errorAP N d)
      ≤ η*N/Real.log N := by
  obtain ⟨C,hC,H⟩ := dyadic_mean_of_level level hβ
    (show β < (β+θ)/2 by linarith) (show (β+θ)/2 < θ by linarith) 2 (by decide)
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [H,logs.eventually_ge_atTop (C/η),eventually_gt_atTop (1:ℕ)] with N h hlarge hn
  have L := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change C/η ≤ Real.log N at hlarge
  have hC' := (div_le_iff₀ he).mp hlarge
  apply h.trans
  rw [sq,← div_div]
  apply div_le_div_of_nonneg_right _ L.le
  apply (div_le_iff₀ L).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg (α:=ℝ) N)]

theorem supported {α s β : ℝ} (hs : 0 < s) (hβ : α*s < β) :
    ∀ᶠ N : ℕ in atTop, (cutoff α N:ℝ)^s ≤ (N:ℝ)^β := by
  let a := α*s
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hβ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((2:ℝ)^a)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hN hn
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  calc
    _ ≤ ((2*(N:ℝ))^α)^s :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hs.le
    _ = (2:ℝ)^a*(N:ℝ)^a := by rw [← Real.rpow_mul (by positivity),Real.mul_rpow (by norm_num) hp.le]
    _ ≤ (N:ℝ)^(β-a)*(N:ℝ)^a := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [← Real.rpow_add hp,sub_add_cancel]

/-- The chosen sieve parameter leaves a power margin below θ. -/
def parameter (θ α : ℝ) := 2+(θ-2*α)/2

/-- An explicit coefficient, deliberately smaller than the limiting sieve coefficient. -/
def coefficient (θ α : ℝ) := Real.log (parameter θ α-1)/(4*parameter θ α)

theorem coefficient_pos {θ α : ℝ} (h : 2*α < θ) : 0 < coefficient θ α := by
  have hs : 2 < parameter θ α := by unfold parameter; linarith
  exact div_pos (Real.log_pos (by linarith)) (by linarith)

/-- The available one-dimensional coefficient tends to zero at the
boundary. Subtracting a fixed positive loss cannot cover all positive
distances from that boundary. -/
theorem coefficient_tendsto_boundary (α : ℝ) :
    Tendsto (fun θ : ℝ => coefficient θ α) (𝓝 (2*α)) (𝓝 0) := by
  have cont : ContinuousAt (fun θ : ℝ => coefficient θ α) (2*α) := by
    unfold coefficient parameter
    fun_prop (disch := norm_num)
  convert cont.tendsto using 1
  norm_num [coefficient,parameter]

private theorem rough_lower {θ α : ℝ} (level : HasPrimeDistributionLevel θ)
    (ht : θ ≤ 1) (ha : 0 < α) (hgap : 2*α < θ) :
    ∀ᶠ N : ℕ in atTop, coefficient θ α*N/(Real.log N)^2 ≤ (count N (cutoff α N):ℝ) := by
  let s := parameter θ α
  have hs : 2<s := by dsimp [s,parameter]; linarith
  have hs3 : s≤3 := by dsimp [s,parameter]; linarith
  have has : α*s < θ := by
    dsimp [s,parameter]
    nlinarith only [mul_nonneg (show 0≤1-α by linarith) (sub_nonneg.mpr hgap.le),hgap]
  let β := (α*s+θ)/2
  have hb : 0 < β := by dsimp [β]; nlinarith [mul_pos ha (show 0<s by linarith)]
  have hbθ : β < θ := by dsimp [β]; linarith
  let z := cutoff α
  let D := fun N => (z N:ℝ)^s
  have hz : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop ha).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have hD : Tendsto D atTop atTop := (tendsto_rpow_atTop (show 0<s by linarith)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hz)
  have hl : 0 < lowerInitial s := by
    unfold lowerInitial
    exact div_pos (mul_pos (by positivity) (Real.log_pos (by linarith))) (by linarith)
  have ratio := eventually_ratio_lower (fun N => oddPrimes (z N)) z D hs hs3 hD
    (hz.eventually_ge_atTop 2) ((parameter_power s).comp hz)
    (fun _ _ => primes) (fun _ _ hp => (sizes hp).1) (c:=lowerInitial s/2) (by linarith)
  let c := coefficient θ α
  have hc : 0<c := coefficient_pos hgap
  have zn := supported (α:=α) (s:=1) (β:=1) (by norm_num) (by rw [mul_one]; linarith)
  have cap := supported (α:=α) (s:=s) (β:=β) (by linarith) (by dsimp [β]; linarith)
  filter_upwards [ratio,hz.eventually product_lower,zn,cap,hD.eventually_gt_atTop 1,
    level_error level hb hbθ hc,eventually_gt_atTop (1:ℕ),hz.eventually_ge_atTop 2]
    with N rat prod zN dN d1 err hn hzN
  let V := sieveProduct (oddPrimes (z N)) primeDensity (z N+1)
  let R := rosserEval (oddPrimes (z N)) primeDensity (z N+1) false (D N)
  have vp : 0<V := primeDensity_sieveProduct_pos _ (fun _ => primes) (fun _ hp => (sizes hp).1) _
  have L := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have zpos : (0:ℝ)<z N := by exact_mod_cast (show 0<z N by omega)
  change (z N:ℝ)^(1:ℝ) ≤ (N:ℝ)^(1:ℝ) at zN
  simp only [Real.rpow_one] at zN
  change lowerInitial s/2 ≤ R/V at rat
  change (1315/1000:ℝ)*Real.exp (-Real.eulerMascheroniConstant) ≤ V*Real.log (z N) at prod
  have vl : Real.exp (-Real.eulerMascheroniConstant) ≤ V*Real.log N := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.log_le_log zpos zN) vp.le)
    linarith only [prod,Real.exp_pos (-Real.eulerMascheroniConstant)]
  have expl : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have sc : lowerInitial s/2*Real.exp (-Real.eulerMascheroniConstant) = 4*c := by
    dsimp [lowerInitial,c,coefficient]
    change 2*Real.exp _*Real.log (s-1)/s/2*Real.exp _ = 4*(Real.log (s-1)/(4*s))
    calc
      _ = (Real.exp Real.eulerMascheroniConstant*Real.exp (-Real.eulerMascheroniConstant))*
          (Real.log (s-1)/s) := by ring
      _ = _ := by rw [expl]; ring
  have pol : 4*c ≤ R*Real.log N := by
    rw [←sc]
    calc
      _ ≤ lowerInitial s/2*(V*Real.log N) := mul_le_mul_of_nonneg_left vl (by linarith)
      _ = (lowerInitial s/2*V)*Real.log N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ vp).mp rat) L.le
  have hw := count_times_log (N:=N) (z:=z N) (D:=D N) d1 (dN.trans_lt (Nat.lt_floor_add_one _))
  have hlow := (sub_le_sub_left err _).trans hw
  have h := mul_le_mul_of_nonneg_right hlow L.le
  rw [sub_mul,div_mul_cancel₀ _ L.ne'] at h
  apply (div_le_iff₀ (sq_pos_of_pos L)).mpr

  change _ ≤ (count N (z N):ℝ)*_
  change ((N:ℝ)/2*R)*Real.log N-c*N ≤ _ at h
  nlinarith only [h,mul_le_mul_of_nonneg_left pol (Nat.cast_nonneg (α:=ℝ) N)]

private lemma minFac_power {m : ℕ} (hm : m ≠ 0) :
    m.minFac ^ m.primeFactorsList.length ≤ m := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) : m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ]
      rw [mul_comm]
      exact Nat.mul_le_mul (hl p (by simp)) (ih (fun a h => hl a (by simp [h])))
  apply (aux m.primeFactorsList ?_).trans_eq (Nat.prod_primeFactorsList hm)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactorsList hp
  exact Nat.minFac_le_of_dvd pp.two_le ((Nat.mem_primeFactorsList_iff_dvd hm pp).mp hp)

theorem count_le {α : ℝ} {k N : ℕ} (hk : 0 < k) (hα : 1/(k:ℝ) ≤ α) :
    count N (cutoff α N) ≤ (companions N (k-1) α).card := by
  apply card_le_card
  intro q hq
  obtain ⟨hband,hcop⟩ := mem_filter.mp hq
  obtain ⟨hprimeband,hlower⟩ := mem_filter.mp hband
  obtain ⟨hqI,hp⟩ := mem_filter.mp hprimeband
  obtain ⟨_,hqN⟩ := mem_Icc.mp hqI
  have hp2 := hp.two_le
  have hI : q∈Ioc (N/2) N := mem_Ioc.mpr ⟨by omega,hqN⟩
  have hX : 1 ≤ 2*(N:ℝ) := by exact_mod_cast (show 1≤2*N by omega)
  have hm : 2*q-1 ≠ 1 := by omega
  have hm' : 2*q-1 ≠ 0 := by omega
  have rough (p : ℕ) (pr : p.Prime) (hd : p∣2*q-1) : (2*(N:ℝ))^α < p := by
    by_contra! hsmall
    have hpz : p ≤ cutoff α N := Nat.le_floor hsmall
    have ho : p≠2 := by rintro rfl; obtain ⟨j,hj⟩ := hd; omega
    have pp : p∈oddPrimes (cutoff α N) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := pr.two_le; omega,hpz⟩,pr⟩
    change Nat.Coprime (RoughSieve.primorial (cutoff α N)) _ at hcop
    rw [RoughSieve.primorial,Nat.coprime_prod_left_iff] at hcop
    exact pr.coprime_iff_not_dvd.mp (hcop p pp) hd
  apply mem_filter.mpr
  refine ⟨hI,hp,?_,rough⟩
  by_contra! hlen
  have lelen : k ≤ (2*q-1).primeFactorsList.length := by omega
  have base := (Real.rpow_le_rpow_of_exponent_le hX hα).trans_lt
    (rough _ (Nat.minFac_prime hm) (Nat.minFac_dvd _))
  rw [one_div,Real.rpow_inv_lt_iff_of_pos (by positivity) (Nat.cast_nonneg _)
    (by exact_mod_cast hk : (0:ℝ)<k),Real.rpow_natCast] at base
  have lt : 2*N < (2*q-1).minFac^k := by exact_mod_cast base
  have hmf := Nat.minFac_pos (2*q-1)
  have := (Nat.pow_le_pow_right hmf lelen).trans (minFac_power hm')
  omega

/-- All sufficiently large windows, with an explicit positive coefficient. -/
theorem dyadic_rough_factor_count {θ α : ℝ} {k : ℕ} (level : HasPrimeDistributionLevel θ)
    (ht : θ≤1) (hα : 0<α) (gap : 2*α<θ) (hk : 0<k) (hcut : 1/(k:ℝ)≤α) :
    ∀ᶠ N : ℕ in atTop, coefficient θ α*N/(Real.log N)^2 ≤
      ((companions N (k-1) α).card:ℝ) := by
  filter_upwards [rough_lower level ht hα gap] with N hN
  exact hN.trans (Nat.cast_le.mpr (count_le hk hcut))

/-- Above level two thirds, the strict cube-root cutoff leaves at most two factors. -/
theorem dyadic_chen_cube_root {θ : ℝ} (level : HasPrimeDistributionLevel θ)
    (ht : θ≤1) (hθ : 2/3 < θ) :
    ∀ᶠ N : ℕ in atTop, coefficient θ (1/3)*N/(Real.log N)^2 ≤
      ((companions N 2 (1/3)).card:ℝ) :=
  dyadic_rough_factor_count (k:=3) level ht (by norm_num) (by linarith) (by decide) (by norm_num)

theorem dyadic_chen_three_elevenths_above_two_thirds {θ : ℝ} (level : HasPrimeDistributionLevel θ)
    (ht : θ≤1) (hθ : 2/3<θ) :
    ∀ᶠ N : ℕ in atTop, coefficient θ (1/3)*N/(Real.log N)^2 ≤
      ((companions N 2 (3/11)).card:ℝ) := by
  filter_upwards [dyadic_chen_cube_root level ht hθ,eventually_ge_atTop (1:ℕ)] with N hN hn
  apply hN.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hb,hp,hk,hrough⟩ := mem_filter.mp hq
  apply mem_filter.mpr
  refine ⟨hb,hp,hk,fun p pp hd => ?_⟩
  have hn' : (1:ℝ)≤2*N := by exact_mod_cast (show 1≤2*N by omega)
  exact (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (3/11:ℝ)≤1/3)).trans_lt (hrough p pp hd)

/-- At level one every fixed exponent from 1/3 up to, but excluding, 1/2 works. -/
theorem dyadic_chen_of_eh (level : HasPrimeDistributionLevel 1) {α : ℝ}
    (hlo : 1/3 ≤ α) (hhi : α < 1/2) :
    ∀ᶠ N : ℕ in atTop, coefficient 1 α*N/(Real.log N)^2 ≤
      ((companions N 2 α).card:ℝ) :=
  dyadic_rough_factor_count (k:=3) level le_rfl (by linarith) (by linarith) (by decide) (by simpa using hlo)

/-- On the 3/11 cutoff, the elementary factor count leaves a possible third factor. -/
theorem dyadic_three_factors_three_elevenths {θ : ℝ} (level : HasPrimeDistributionLevel θ)
    (ht : θ≤1) (hθ : 6/11 < θ) :
    ∀ᶠ N : ℕ in atTop, coefficient θ (3/11)*N/(Real.log N)^2 ≤
      ((companions N 3 (3/11)).card:ℝ) :=
  dyadic_rough_factor_count (k:=4) level ht (by norm_num) (by linarith) (by decide) (by norm_num)

/-- Ordered triples, including repeated factors, on the actual dyadic window.
The primality condition is imposed on the recovered shift. -/
def roughTriples (N : ℕ) (α : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  let primes := (range (2*N)).filter Nat.Prime
  (primes ×ˢ (primes ×ˢ primes)).filter (fun a =>
    let r := a.1
    let s := a.2.1
    let t := a.2.2
    r ≤ s ∧ s ≤ t ∧ (2*(N:ℝ))^α < r ∧ N ≤ r*s*t ∧ r*s*t < 2*N ∧
      r*s*t % 4 = 1 ∧ ((r*s*t+1)/2).Prime)

private def recover (a : ℕ × ℕ × ℕ) := (a.1*a.2.1*a.2.2+1)/2

/-- The unsieved sequence of ordered products for the switching argument. -/
def tripleRegion (N : ℕ) (α : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  let primes := (range (2*N)).filter Nat.Prime
  (primes ×ˢ (primes ×ˢ primes)).filter (fun a =>
    let r := a.1
    let s := a.2.1
    let t := a.2.2
    r ≤ s ∧ s ≤ t ∧ (2*(N:ℝ))^α < r ∧ N ≤ r*s*t ∧ r*s*t < 2*N ∧ r*s*t % 4 = 1)

/-- Divisibility of the recovered integer is a progression condition on the product. -/
def tripleProgression (N : ℕ) (α : ℝ) (d : ℕ) : ℕ :=
  ((tripleRegion N α).filter (fun a => d ∣ recover a)).card

private theorem upper_indicator (z : ℕ) (D : ℝ) (m : ℕ) :
    (if (RoughSieve.primorial z).Coprime m then 1 else 0) ≤
      ∑ d ∈ (RoughSieve.primorial z).divisors,
        if d∣m then rosserCoefficient (oddPrimes z) (z+1) true D d else 0 := by
  have h0 : RoughSieve.primorial z ≠ 0 := by
    intro h; simpa [h] using odd_primorial z
  have hdiv : (RoughSieve.primorial z).divisors.filter (· ∣ m) = (Nat.gcd (RoughSieve.primorial z) m).divisors := by
    ext d
    have hG : Nat.gcd (RoughSieve.primorial z) m ≠ 0 := by simp [h0]
    simp [Nat.mem_divisors,h0,hG,Nat.dvd_gcd_iff]
  rw [←sum_filter,hdiv]
  exact rosserCoefficient_isUpperMoebius (oddPrimes z) (fun _ => primes) (z+1) D _

/-- The switched upper sieve accepts any roughness exponent, any real level
and any reference mass. Each modulus below the level is charged at most once. -/
theorem triple_upper_of_progressions {N z : ℕ} (α B D : ℝ) (hz : z≤N/2) (hD : 1<D) :
    ((roughTriples N α).card:ℝ) ≤ B*rosserEval (oddPrimes z) primeDensity (z+1) true D +
      ∑ d ∈ (RoughSieve.primorial z).divisors.filter (fun d : ℕ => (d:ℝ)<D),
        |(tripleProgression N α d:ℝ) - B/d.totient| := by
  let w := rosserCoefficient (oddPrimes z) (z+1) true D
  have sr : roughTriples N α = (tripleRegion N α).filter (fun a => (recover a).Prime) := by
    ext a
    simp only [roughTriples,tripleRegion,recover,mem_filter]
    tauto
  have isbig {a : ℕ × ℕ × ℕ} (ha : a∈tripleRegion N α) : z<recover a := by
    have h := (mem_filter.mp ha).2.2.2.2.1
    have odd := (mem_filter.mp ha).2.2.2.2.2.2
    unfold recover
    omega
  have sifted : ((roughTriples N α).card:ℝ) ≤
      ∑ d ∈ (RoughSieve.primorial z).divisors, w d * (tripleProgression N α d:ℝ) := by
    rw [sr,natCast_card_filter]
    calc
      _ ≤ ∑ a ∈ tripleRegion N α, ∑ d ∈ (RoughSieve.primorial z).divisors,
            if d∣recover a then w d else 0 := by
        apply sum_le_sum
        intro a ha
        apply le_trans _ (upper_indicator z D (recover a))
        by_cases hp : (recover a).Prime
        · have hc : (RoughSieve.primorial z).Coprime (recover a) := by
            apply Nat.Coprime.symm
            apply hp.coprime_iff_not_dvd.mpr
            intro hd
            obtain ⟨p,mem,hdv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
            have he := (Nat.prime_dvd_prime_iff_eq hp (primes mem)).mp hdv
            have small := (sizes mem).2
            have big := isbig ha
            omega
          rw [if_pos hp]
          split <;> exact le_rfl
        · simp [hp]
          split <;> norm_num
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [tripleProgression,natCast_card_filter,mul_sum]
        simp only [mul_ite,mul_one,mul_zero]
  have main := rosser_main_sum (oddPrimes z) (fun _ => primes) (z+1) true D primeDensity density_mult
  change (∑ d ∈ (RoughSieve.primorial z).divisors, w d*primeDensity d) = _ at main
  apply sifted.trans
  rw [←main,mul_sum,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases hd : (d:ℝ)<D
  · rw [if_pos hd]
    let E := (tripleProgression N α d:ℝ)-B/d.totient
    have h : w d*E ≤ |E| := calc
      _ ≤ |w d*E| := le_abs_self _
      _ = _ := abs_mul .. 
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg E) (abs_rosserCoefficient_le_one _ _ _ _ _)
    dsimp [E] at h
    rw [primeDensity_apply]
    simp only [div_eq_mul_inv] at h ⊢
    linear_combination h
  · have hzero := rosserCoefficient_eq_zero_of_level (oddPrimes z) (fun _ => primes)
        (z+1) true D hD d (le_of_not_gt hd)
    simp [w,hzero,hd]

/-- A mean discrepancy on the switched product sequence. The reference mass
is independent of the modulus. This is a distinct distribution hypothesis
from the one on primes in the original sequence. -/
def HasTriprimeDistributionLevel (θ α : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ β : ℝ, 0<β → β<θ → ∀ η : ℝ, 0<η → ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ (Icc 1 ⌊(N:ℝ)^β⌋₊).filter Odd,
      |(tripleProgression N α d:ℝ)-B N/d.totient|) ≤ η*N/(Real.log N)^2

/-- The mean bound for the actual triple-product progressions supports any
strictly smaller exponent in the upper sieve. -/
theorem triple_upper_at_level {θ α β η : ℝ} {B : ℕ → ℝ}
    (level : HasTriprimeDistributionLevel θ α B) (hβ : 0<β) (hβθ : β<θ) (hη : 0<η)
    (z : ℕ → ℕ) (hz : ∀ᶠ N : ℕ in atTop, z N ≤ N/2) :
    ∀ᶠ N : ℕ in atTop, ((roughTriples N α).card:ℝ) ≤
      B N*rosserEval (oddPrimes (z N)) primeDensity (z N+1) true ((N:ℝ)^β) + η*N/(Real.log N)^2 := by
  filter_upwards [level β hβ hβθ η hη,hz,eventually_gt_atTop (1:ℕ)] with N hmean hcut hN
  have hD := Real.one_lt_rpow (show (1:ℝ)<N by exact_mod_cast hN) hβ
  apply (triple_upper_of_progressions α (B N) _ hcut hD).trans
  apply _root_.add_le_add le_rfl
  apply le_trans _ hmean
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro d hd
  obtain ⟨hdv,hsmall⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv,Nat.le_floor hsmall.le⟩,
    Odd.of_dvd_nat (odd_primorial (z N)) (Nat.mem_divisors.mp hdv).1⟩

/-- A finite change of variables isolates precisely the triple-prime
contribution which must be subtracted from a rough three-factor estimate. -/
theorem three_factor_partition (N : ℕ) (α : ℝ) :
    (companions N 3 α).card = (companions N 2 α).card + (roughTriples N α).card := by
  let S := companions N 3 α
  let bad := S.filter (fun q => ¬(2*q-1).primeFactorsList.length ≤ 2)
  have good : S.filter (fun q => (2*q-1).primeFactorsList.length ≤ 2) = companions N 2 α := by
    ext q
    simp only [S,companions,mem_filter]
    grind
  have sum := card_filter_add_card_filter_not (s:=S) (p:=fun q => (2*q-1).primeFactorsList.length ≤ 2)
  rw [good] at sum
  apply sum.symm.trans
  congr 1
  symm
  have decode {r s t : ℕ} (h : (r,s,t) ∈ roughTriples N α) :
      recover (r,s,t) ∈ bad ∧ (2*recover (r,s,t)-1).primeFactorsList = [r,s,t] := by
    obtain ⟨hbox,hrs,hst,hr,hl,hu,ho,hq⟩ := mem_filter.mp h
    simp only [mem_product,mem_filter,mem_range] at hbox
    rcases hbox with ⟨⟨_,h1⟩,⟨_,h2⟩,_,h3⟩
    change r*s*t % 4 = 1 at ho
    change N ≤ r*s*t at hl
    change r*s*t < 2*N at hu
    have heq : 2*recover (r,s,t)-1 = r*s*t := by dsimp [recover]; omega
    have hi : recover (r,s,t) ∈ Ioc (N/2) N := by apply mem_Ioc.mpr; change N/2 < (r*s*t+1)/2 ∧ (r*s*t+1)/2 ≤ N; omega
    have perm : [r,s,t].Perm (2*recover (r,s,t)-1).primeFactorsList := by
      apply Nat.primeFactorsList_unique
      · simp [heq,Nat.mul_assoc]
      · simp [h1,h2,h3]
    have hf := (perm.eq_of_pairwise' (by simp [hrs,hst,hrs.trans hst])
      (Nat.primeFactorsList_sorted _).pairwise).symm
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hq,by simp [hf],?_⟩,by simp [hf]⟩,hf⟩
    intro p pp hd
    have hm : 2*recover (r,s,t)-1 ≠ 0 := by
      rw [heq]; exact (Nat.mul_pos (Nat.mul_pos h1.pos h2.pos) h3.pos).ne'
    have mem := (Nat.mem_primeFactorsList_iff_dvd hm pp).mpr hd
    rw [hf] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact hr
    · exact hr.trans_le (by exact_mod_cast hrs)
    · exact hr.trans_le (by exact_mod_cast hrs.trans hst)
  apply card_bij (fun a _ => recover a)
  · rintro ⟨r,s,t⟩ h
    exact (decode h).1
  · rintro ⟨r,s,t⟩ h ⟨r',s',t'⟩ h' eq
    have hf := (decode h).2
    rw [eq,(decode h').2] at hf
    simpa using hf.symm
  · intro q hq
    obtain ⟨hm,hbad⟩ := mem_filter.mp hq
    obtain ⟨hb,pp,hn,hr⟩ := mem_filter.mp hm
    obtain ⟨qlo,qhi⟩ := mem_Ioc.mp hb
    have qp := pp.two_le
    have len : (2*q-1).primeFactorsList.length = 3 := by omega
    obtain ⟨r,s,t,hf⟩ := List.length_eq_three.mp len
    have members (p : ℕ) (hp : p ∈ [r,s,t]) : p.Prime ∧ p ∣ 2*q-1 :=
      (Nat.mem_primeFactorsList (by omega : 2*q-1≠0)).mp (by rw [hf]; exact hp)
    obtain ⟨h1,d1⟩ := members r (by simp)
    obtain ⟨h2,_⟩ := members s (by simp)
    obtain ⟨h3,_⟩ := members t (by simp)
    have sorted := (Nat.primeFactorsList_sorted (2*q-1)).pairwise
    rw [hf] at sorted
    simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp,
      List.Pairwise.nil,List.not_mem_nil,false_implies,implies_true,and_true] at sorted
    have hrs : r ≤ s := by grind
    have hst : s ≤ t := by grind
    have prod := Nat.prod_primeFactorsList (by omega : 2*q-1≠0)
    rw [hf] at prod
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one,←Nat.mul_assoc] at prod
    have back : recover (r,s,t) = q := by dsimp [recover]; omega
    refine ⟨(r,s,t),mem_filter.mpr ⟨?_,hrs,hst,hr _ h1 d1,by change N ≤ r*s*t; omega,by change r*s*t < 2*N; omega,?_,?_⟩,back⟩
    · have ht := Nat.le_mul_of_pos_left t (Nat.mul_pos h1.pos h2.pos)
      simpa only [mem_product,mem_filter,mem_range] using
        (show (r<2*N ∧ r.Prime) ∧ (s<2*N ∧ s.Prime) ∧ (t<2*N ∧ t.Prime) from
          ⟨⟨by omega,h1⟩,⟨by omega,h2⟩,by omega,h3⟩)
    · change r*s*t % 4 = 1
      have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1.two_le h2.two_le) h3.two_le
      have ho := pp.odd_of_ne_two (by norm_num at h8; omega)
      obtain ⟨j,hj⟩ := ho
      omega
    · change (recover (r,s,t)).Prime
      rwa [back]

/-- A quantitative entry point for a switched upper sieve on the ordered
triples. The upper bound must leave a positive margin below the base count. -/
theorem dyadic_chen_three_elevenths_of_switch {θ c : ℝ}
    (level : HasPrimeDistributionLevel θ) (ht : θ≤1) (hθ : 6/11 < θ)
    (hswitch : ∀ᶠ N : ℕ in atTop,
      ((roughTriples N (3/11)).card:ℝ) ≤ (coefficient θ (3/11)-c)*N/(Real.log N)^2) :
    ∀ᶠ N : ℕ in atTop, c*N/(Real.log N)^2 ≤ ((companions N 2 (3/11)).card:ℝ) := by
  filter_upwards [dyadic_three_factors_three_elevenths level ht hθ,hswitch] with N many few
  rw [three_factor_partition,Nat.cast_add] at many
  rw [sub_mul,sub_div] at few
  linarith

/-- An upper distribution estimate and a numerical margin in the *unsieved*
triple main term suffice. Both assumptions have quantities independent of
primality of the recovered integer. -/
theorem dyadic_chen_three_elevenths_of_progressions {θ β c η : ℝ} {B : ℕ → ℝ}
    (primeLevel : HasPrimeDistributionLevel θ) (ht : θ≤1) (hθ : 6/11<θ)
    (switchedLevel : HasTriprimeDistributionLevel θ (3/11) B)
    (hβ : 0<β) (hβθ : β<θ) (hη : 0<η)
    (z : ℕ → ℕ) (hz : ∀ᶠ N : ℕ in atTop, z N≤N/2)
    (margin : ∀ᶠ N : ℕ in atTop,
      B N*rosserEval (oddPrimes (z N)) primeDensity (z N+1) true ((N:ℝ)^β)
        ≤ (coefficient θ (3/11)-c-η)*N/(Real.log N)^2) :
    ∀ᶠ N : ℕ in atTop, c*N/(Real.log N)^2 ≤ ((companions N 2 (3/11)).card:ℝ) := by
  apply dyadic_chen_three_elevenths_of_switch primeLevel ht hθ
  filter_upwards [triple_upper_at_level switchedLevel hβ hβθ hη z hz,margin] with N upper mass
  apply upper.trans
  apply (_root_.add_le_add mass le_rfl).trans_eq
  ring

local notation "C₂" => ErdosSeriesLimit.twinPrimeConstant

/-- A sharper base count at the fixed level 4/7 uses the normalization of the
twin-prime Euler product and a sieve parameter close to 44/21. -/
theorem four_sevenths_base_sharp {θ : ℝ} (level : HasPrimeDistributionLevel θ) (ht : 4/7≤θ) :
    ∀ᶠ N : ℕ in atTop, (318/1000:ℝ)*C₂*N/(Real.log N)^2 ≤
      ((companions N 3 (3/11)).card:ℝ) := by
  let z := cutoff (3/11)
  let s : ℝ := 2619/1250
  let D := fun N => (z N:ℝ)^s
  let E := Real.exp Real.eulerMascheroniConstant
  have e : 0<E := Real.exp_pos _
  have cpos := twin_constant_pos
  have eid : E*Real.exp (-Real.eulerMascheroniConstant)=1 := by
    dsimp [E]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hs : (2:ℝ)<s := by norm_num [s]
  have hz : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/11)).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have hd : Tendsto D atTop atTop := (tendsto_rpow_atTop (show 0<s by linarith)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hz)
  have hl : (217/2500:ℝ) < 2*Real.log (s-1)/s := by
    have h := Real.abs_log_sub_add_sum_range_le (x:=-(119/1250:ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ,abs_le] at h
    norm_num [s]
    linarith
  have prof : E*(217/2500)<lowerInitial s := by
    unfold lowerInitial
    calc
      _ < E*(2*Real.log (s-1)/s) := mul_lt_mul_of_pos_left hl e
      _ = _ := by dsimp [E]; ring
  have ratio := eventually_ratio_lower (fun N => oddPrimes (z N)) z D hs (by norm_num [s]) hd
    (hz.eventually_ge_atTop 2) ((parameter_power s).comp hz)
    (fun _ _ => primes) (fun _ _ hp => (sizes hp).1) prof
  have v := product_limit.eventually_const_lt (show (199999/100000:ℝ)*C₂*Real.exp (-Real.eulerMascheroniConstant) <
      2*C₂*Real.exp (-Real.eulerMascheroniConstant) by
    nlinarith only [mul_pos cpos (Real.exp_pos (-Real.eulerMascheroniConstant))])
  have zcap := supported (α:=3/11) (β:=27273/100000) (s:=1) (by norm_num) (by norm_num)
  have dcap := supported (α:=3/11) (β:=57142/100000) (s:=s) (by linarith) (by norm_num [s])
  have err := level_error level (β:=57142/100000) (by norm_num) ((by norm_num : (57142/100000:ℝ)<4/7).trans_le ht)
    (η:=C₂/100000) (by positivity)
  filter_upwards [ratio,hz.eventually v,zcap,dcap,hd.eventually_gt_atTop 1,err,
    hz.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with N hratio hprod hcap hdN hd1 herr hzN hn
  let V := sieveProduct (oddPrimes (z N)) primeDensity (z N+1)
  let R := rosserEval (oddPrimes (z N)) primeDensity (z N+1) false (D N)
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have zp : (0:ℝ)<z N := by exact_mod_cast (show 0<z N by omega)
  have Lz := Real.log_pos (show (1:ℝ)<z N by exact_mod_cast (show 1<z N by omega))
  have L := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have vpos : 0<V := primeDensity_sieveProduct_pos _ (fun _ => primes) (fun _ h => (sizes h).1) _
  change E*(217/2500) ≤ R/V at hratio
  have rr := (le_div_iff₀ vpos).mp hratio
  have rp : 0≤R := (mul_nonneg (by positivity) vpos.le).trans rr
  change (z N:ℝ)^(1:ℝ) ≤ (N:ℝ)^(27273/100000:ℝ) at hcap
  rw [Real.rpow_one] at hcap
  have logcap := Real.log_le_log zp hcap
  rw [Real.log_rpow hn'] at logcap
  change _ < V*Real.log (z N) at hprod
  have scaled := mul_le_mul_of_nonneg_left hprod.le (show 0≤E*(217/2500) by positivity)
  have lower : (217/2500)*(199999/100000)*C₂ ≤ R*Real.log (z N) := by
    calc
      _ = (E*(217/2500))*((199999/100000)*C₂*Real.exp (-Real.eulerMascheroniConstant)) := by
        calc
          _ = (217/2500)*(199999/100000)*C₂*(E*Real.exp (-Real.eulerMascheroniConstant)) := by rw [eid,mul_one]
          _ = _ := by ring
      _ ≤ _ := by linarith only [scaled,mul_le_mul_of_nonneg_right rr Lz.le]
  have poly : (6361/10000)*C₂ ≤ R*Real.log N := by
    nlinarith only [lower,mul_le_mul_of_nonneg_left logcap rp,cpos]
  have hw := count_times_log (N:=N) (z:=z N) (D:=D N) hd1 (hdN.trans_lt (Nat.lt_floor_add_one _))
  have h := mul_le_mul_of_nonneg_right ((sub_le_sub_left herr _).trans hw) L.le
  rw [sub_mul,div_mul_cancel₀ _ L.ne'] at h
  apply le_trans _ (Nat.cast_le.mpr (count_le (N:=N) (k:=4) (α:=3/11) (by decide) (by norm_num)))
  apply (div_le_iff₀ (sq_pos_of_pos L)).mpr
  change ((N:ℝ)/2*R)*Real.log N-C₂/100000*N ≤ (count N (z N):ℝ)*Real.log N*Real.log N at h
  nlinarith only [h,mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg (α:=ℝ) N)]

/-- The original numerical coefficient follows from the sharper bound. -/
theorem four_sevenths_base {θ : ℝ} (level : HasPrimeDistributionLevel θ) (ht : 4/7≤θ) :
    ∀ᶠ N : ℕ in atTop, (31/100:ℝ)*C₂*N/(Real.log N)^2 ≤
      ((companions N 3 (3/11)).card:ℝ) := by
  filter_upwards [four_sevenths_base_sharp level ht] with N h
  apply le_trans _ h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) twin_constant_pos.le) (Nat.cast_nonneg N)) (sq_nonneg _)

/-- The 3/11 two-factor conclusion with explicit *distribution* inputs.
The first level concerns primes, the second concerns products in the
unsieved region, in residue class 1 modulo 4, with the continuum density.
Neither input tests the primality of the recovered shift. -/
theorem dyadic_chen_three_elevenths_four_sevenths {θ κ : ℝ}
    (primesLevel : HasPrimeDistributionLevel θ) (ht : 4/7≤θ)
    (triplesLevel : HasTriprimeDistributionLevel κ (3/11) triprimeMainTerm) (hk : 1/2<κ) :
    ∀ᶠ N : ℕ in atTop, (1/1000:ℝ)*N/(Real.log N)^2 ≤
      ((companions N 2 (3/11)).card:ℝ) := by
  let z := Chen.switchedCutoff
  let D := Chen.caiLuLevel 0
  have limits := Chen.caiLuLevel_limits 0
  have cpos := twin_constant_pos
  have poly := Chen.switched_rosser_polynomial limits.1 limits.2 (ε:=C₂/100) (by positivity)
  have err := triplesLevel (1/2) (by norm_num) hk (C₂/1000) (by positivity)
  filter_upwards [four_sevenths_base primesLevel ht,poly,err,limits.1.eventually_gt_atTop 1,
    eventually_ge_atTop (10:ℕ)] with N base main rem hd hn
  have logpos := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have cap : z N ≤ N/2 := by
    by_contra! h
    have hh := (le_rootCutoff_iff (by decide : 0<4) N _).mp (Nat.succ_le_of_lt h)
    have h1 : 5 ≤ N/2 := by omega
    have h2 : 2*N ≤ 4*(N/2)+2 := by omega
    nlinarith [Nat.le_mul_self (N/2)]
  have bd : D N ≤ (N:ℝ)^(1/2:ℝ) := by
    dsimp [D,Chen.caiLuLevel]
    rw [Real.mul_rpow (by norm_num) npos.le]
    simp only [pow_zero,mul_one]
    have two : (2:ℝ)^(1/2:ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by norm_num : (1/2:ℝ)≤1)
    nlinarith only [mul_le_mul_of_nonneg_right two (Real.rpow_nonneg npos.le (1/2:ℝ)),
      Real.rpow_nonneg npos.le (1/2:ℝ)]
  have herr : (∑ d ∈ (RoughSieve.primorial (z N)).divisors.filter (fun d : ℕ => (d:ℝ)<D N),
      |(tripleProgression N (3/11) d:ℝ)-triprimeMainTerm N/d.totient|) ≤
      (C₂/1000)*N/(Real.log N)^2 := by
    apply le_trans _ rem
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro d hd
    obtain ⟨hdv,hsmall⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv,Nat.le_floor (hsmall.le.trans bd)⟩,
      Odd.of_dvd_nat (odd_primorial _) (Nat.mem_divisors.mp hdv).1⟩
  let P := rosserEval (oddPrimes (z N)) primeDensity (z N+1) true (D N)
  change P*Real.log N ≤ 8*C₂+C₂/100 at main
  obtain ⟨B0,Bcap⟩ := triprimeMainTerm_bounds (by omega : 1<N)
  let U := (N:ℝ)/(Real.log N)^2
  have u0 : 0≤U := by dsimp [U]; positivity
  have mass : ((roughTriples N (3/11)).card:ℝ) ≤ (308/1000)*C₂*U := by
    apply (triple_upper_of_progressions (3/11) (triprimeMainTerm N) _ cap hd).trans
    have p1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ logpos).mpr main) B0
    have p2 := mul_le_mul_of_nonneg_right Bcap (show 0≤(8*C₂+C₂/100)/Real.log N by positivity)
    change triprimeMainTerm N*P+_ ≤ _
    apply (_root_.add_le_add (p1.trans p2) herr).trans
    calc
      _ = ((153/4000)*(8+1/100)+1/1000)*C₂*U := by dsimp [U]; ring
      _ ≤ _ := by nlinarith only [mul_nonneg cpos.le u0]
  rw [three_factor_partition,Nat.cast_add] at base
  have cu := mul_le_mul_of_nonneg_right twin_constant_lower u0
  change (1/1000:ℝ)*(N:ℝ)/(Real.log N)^2 ≤ _
  rw [mul_div_assoc] at base ⊢
  change (31/100)*C₂*U ≤ _ at base
  change (1/1000)*U ≤ _
  linarith

private lemma common_cutoff_upper {s u : ℝ} (hs : 2<s) (hs3 : s<3) (hu : upperInitial s < u) :
    ∀ᶠ z : ℕ in atTop, rosserEval (oddPrimes z) primeDensity (z+1) true ((z:ℝ)^s) ≤
      sieveProduct (oddPrimes z) primeDensity (z+1)*u := by
  let ε := (u - upperInitial s)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hparam := parameter_power s
  have cont : ContinuousAt upperInitial s := by unfold upperInitial; fun_prop (disch := linarith)
  have close := (cont.tendsto.comp hparam).eventually_lt_const
    (show upperInitial s < u-ε by dsimp [ε]; linarith)
  have dlarge := (tendsto_rpow_atTop (show 0<s by linarith)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have bound := dlarge.eventually (eventually_rosser_upper_polynomial_calibrated 2 3 ε
    (by norm_num) (by norm_num) (by norm_num) hε)
  filter_upwards [bound,close,hparam.eventually_const_lt hs,hparam.eventually_lt_const hs3,
    eventually_ge_atTop (2:ℕ)] with z he hl h1 h2 hz
  apply (he z hz h1.le h2.le (oddPrimes z) (fun _ => primes) (fun _ hp => (sizes hp).1)).trans
  apply mul_le_mul_of_nonneg_left _ (primeDensity_sieveProduct_pos (oddPrimes z) (fun _ => primes)
    (fun _ hp => (sizes hp).1) _).le
  change upperInitial (sieveParameter ((z:ℝ)^s) ((z:ℝ)+1)) < u-ε at hl
  change 2*Real.exp Real.eulerMascheroniConstant/sieveParameter ((z:ℝ)^s) ((z:ℝ)+1)+ε ≤ u
  unfold upperInitial at hl
  linarith

/-- An explicit positive coefficient for the common-level sieve. -/
def threeEleventhsCoefficient (s : ℝ) : ℝ :=
  (3-tripleVolume (1/4))*(Real.log (s-1)-tripleVolume (1/4))/(16*s)

/-- With one common support exponent strictly below both distribution levels, the upper
and lower Rosser polynomials share the same Euler product. Their difference
is positive precisely when the logarithmic lower profile beats the ordered triple mass. -/
theorem dyadic_chen_three_elevenths_of_log_margin {θ κ s : ℝ}
    (primeLevel : HasPrimeDistributionLevel θ)
    (tripleLevel : HasTriprimeDistributionLevel κ (3/11) triprimeMainTerm)
    (hs : 2<s) (hs3 : s<3) (ht : (3/11)*s<θ) (hk : (3/11)*s<κ)
    (hgap : tripleVolume (1/4) < Real.log (s-1)) :
    0<threeEleventhsCoefficient s ∧ ∀ᶠ N : ℕ in atTop,
      threeEleventhsCoefficient s*N/(Real.log N)^2 ≤ ((companions N 2 (3/11)).card:ℝ) := by
  let J := tripleVolume (1/4)
  have jp : 0≤J := by dsimp [J]; linarith [tripleVolume_enclosure.1]
  have j1 : J≤1 := by dsimp [J]; linarith [tripleVolume_enclosure.2]
  have up : 0<upperInitial s := by unfold upperInitial; positivity [show 0<s by linarith]
  have eq : lowerInitial s = upperInitial s * Real.log (s-1) := by unfold lowerInitial upperInitial; ring
  have gap : J*upperInitial s < lowerInitial s := by
    rw [eq,mul_comm J]
    exact mul_lt_mul_of_pos_left hgap up
  let ε := (lowerInitial s - J*upperInitial s)/4
  have ep : 0<ε := by dsimp [ε]; linarith
  let l := lowerInitial s-ε
  let u := upperInitial s+ε
  have u0 : 0≤u := by dsimp [u]; positivity
  have dif : 0<l-J*u := by
    dsimp [l,u]
    have t := mul_le_mul_of_nonneg_right j1 ep.le
    have e4 : 4*ε = lowerInitial s-J*upperInitial s := by dsimp [ε]; ring
    nlinarith only [e4,t,ep]
  let v := Real.exp (-Real.eulerMascheroniConstant)
  have vp : 0<v := Real.exp_pos _
  let c := (l-J*u)*v/8
  have cp : 0<c := by dsimp [c]; positivity
  have ceq : c=threeEleventhsCoefficient s := by
    calc
      c = threeEleventhsCoefficient s * (Real.exp Real.eulerMascheroniConstant * v) := by
        unfold threeEleventhsCoefficient
        change c=(3-J)*(Real.log (s-1)-J)/(16*s)*(Real.exp Real.eulerMascheroniConstant*v)
        dsimp [c,l,u,ε,lowerInitial,upperInitial]
        field_simp [show s≠0 by linarith] <;> ring
      _ = _ := by dsimp [v]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [←ceq]
  refine ⟨cp,?_⟩
  let β := ((3/11)*s+min θ κ)/2
  have hmin : (3/11)*s < min θ κ := lt_min ht hk
  have hb : (3/11)*s<β := by dsimp [β]; linarith
  have bmin : β < min θ κ := by dsimp [β]; linarith
  have bp : 0<β := by linarith
  let z := cutoff (3/11)
  let D := fun N => (z N:ℝ)^s
  have hz : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/11)).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have hd : Tendsto D atTop atTop := (tendsto_rpow_atTop (show 0<s by linarith)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hz)
  have low := eventually_ratio_lower (fun N => oddPrimes (z N)) z D hs hs3.le hd
    (hz.eventually_ge_atTop 2) ((parameter_power s).comp hz)
    (fun _ _ => primes) (fun _ _ hp => (sizes hp).1) (c:=l) (by dsimp [l]; linarith)
  have high := hz.eventually (common_cutoff_upper hs hs3 (u:=u) (by dsimp [u]; linarith))
  have mean := tripleLevel β bp (bmin.trans_le (min_le_right ..)) c cp
  have err := level_error primeLevel bp (bmin.trans_le (min_le_left ..)) cp
  have cap := supported (α:=3/11) (s:=s) (β:=β) (by linarith) hb
  have zcu := supported (α:=3/11) (s:=3) (β:=1) (by norm_num) (by norm_num)
  filter_upwards [low,high,hz.eventually product_lower,cap,zcu,hd.eventually_gt_atTop 1,
    mean,err,hz.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)]
    with N hlo hup hprod hcap hcub hd1 hmean herr hzN hn
  let V := sieveProduct (oddPrimes (z N)) primeDensity (z N+1)
  let R := rosserEval (oddPrimes (z N)) primeDensity (z N+1) false (D N)
  let P := rosserEval (oddPrimes (z N)) primeDensity (z N+1) true (D N)
  let L := Real.log N
  have lp : 0<L := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have n0 := Nat.cast_nonneg (α:=ℝ) N
  have Vp : 0<V := primeDensity_sieveProduct_pos _ (fun _ => primes) (fun _ hp => (sizes hp).1) _
  change l≤R/V at hlo
  have RL := (le_div_iff₀ Vp).mp hlo
  change P ≤ V*u at hup
  change (z N:ℝ)^(3:ℝ) ≤ (N:ℝ)^(1:ℝ) at hcub
  rw [Real.rpow_one,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hcub
  have cube : z N ^ 3 ≤ N := by exact_mod_cast hcub
  have small : 2*z N ≤ N := by
    apply le_trans _ cube
    have t := Nat.mul_le_mul (show 2≤z N by omega) (show 1≤z N by omega)
    simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul_right (z N) (show 2≤z N*z N by omega)
  have zLn := Real.log_le_log (show (0:ℝ)<z N by exact_mod_cast (show 0<z N by omega))
    (show (z N:ℝ)≤N by exact_mod_cast (show z N≤N by omega))
  change 1315/1000*v ≤ V*Real.log (z N) at hprod
  have vL : v≤V*L := by
    calc
      v ≤ _ := (show v ≤ 1315/1000*v by linarith)
      _ ≤ _ := hprod.trans (mul_le_mul_of_nonneg_left zLn Vp.le)
  have hw := count_times_log (N:=N) (z:=z N) (D:=D N) hd1 (hcap.trans_lt (Nat.lt_floor_add_one _))
  have hc := ((sub_le_sub_left herr _).trans hw).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_le (N:=N) (k:=4) (α:=3/11)
      (by decide) (by norm_num))) lp.le)
  have base := mul_le_mul_of_nonneg_right hc lp.le
  rw [sub_mul,div_mul_cancel₀ _ lp.ne'] at base
  change ((N:ℝ)/2*R)*L-c*N ≤ ((companions N 3 (3/11)).card:ℝ)*L*L at base
  rw [three_factor_partition,Nat.cast_add] at base
  have oddsum : (∑ d ∈ (RoughSieve.primorial (z N)).divisors.filter (fun d : ℕ => (d:ℝ)<D N),
      |(tripleProgression N (3/11) d:ℝ)-triprimeMainTerm N/d.totient|) ≤ c*N/L^2 := by
    apply le_trans _ hmean
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro d hd
    obtain ⟨hdv,hsmall⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv,Nat.le_floor (hsmall.le.trans hcap)⟩,
      Odd.of_dvd_nat (odd_primorial _) (Nat.mem_divisors.mp hdv).1⟩
  have T := triple_upper_of_progressions (3/11) (triprimeMainTerm N) _ (show z N≤N/2 by omega) hd1
  obtain ⟨B0,BJ⟩ := triprimeMainTerm_bounds_sharp hn
  have upper := (_root_.add_le_add (mul_le_mul_of_nonneg_left hup B0) oddsum)
  have T' := T.trans (upper.trans (_root_.add_le_add_left
    (mul_le_mul_of_nonneg_right BJ (mul_nonneg Vp.le u0)) _))
  have T'' := mul_le_mul_of_nonneg_right T' (sq_nonneg L)
  change ((roughTriples N (3/11)).card:ℝ)*L^2 ≤ ((J/2*(N:ℝ)/L)*(V*u)+c*N/L^2)*L^2 at T''
  have alg : ((J/2*(N:ℝ)/L)*(V*u)+c*N/L^2)*L^2 = J/2*N*(V*u)*L+c*N := by
    field_simp [lp.ne']
  rw [alg] at T''
  have lower := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left RL n0) lp.le
  have mass := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vL dif.le) n0
  have cc : 8*c = (l-J*u)*v := by dsimp [c]; ring
  apply (div_le_iff₀ (sq_pos_of_pos lp)).mpr
  have constScaled : (N:ℝ)*(8*c)=(N:ℝ)*((l-J*u)*v) := congrArg ((N:ℝ)*·) cc
  linear_combination (norm := ring_nf <;> norm_num) base + T'' + lower / 2 + mass / 2 + constScaled / 2 + (mul_nonneg cp.le n0)


/-- Both distribution levels may approach the same critical exponent from
above. The critical constant is (3/11)(1+exp(J)) where J is the exact
volume of the ordered triple-prime triangle. -/
theorem dyadic_chen_three_elevenths_above_critical {θ κ : ℝ}
    (primeLevel : HasPrimeDistributionLevel θ)
    (tripleLevel : HasTriprimeDistributionLevel κ (3/11) triprimeMainTerm)
    (ht : (3/11)*(1+Real.exp (tripleVolume (1/4)))<θ)
    (hk : (3/11)*(1+Real.exp (tripleVolume (1/4)))<κ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*N/(Real.log N)^2 ≤ ((companions N 2 (3/11)).card:ℝ) := by
  let J := tripleVolume (1/4)
  have jpos : 0<J := by dsimp [J]; linarith [tripleVolume_enclosure.1]
  have logtwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have ex2 := Real.exp_lt_exp.mpr (show J < Real.log 2 by dsimp [J]; linarith [tripleVolume_enclosure.2])
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at ex2
  have et : 1+Real.exp J < (11/3)*θ := by change (3/11)*(1+Real.exp J)<θ at ht; linarith
  have ek : 1+Real.exp J < (11/3)*κ := by change (3/11)*(1+Real.exp J)<κ at hk; linarith
  obtain ⟨s,ls,su⟩ := exists_between (lt_min
    (show 1+Real.exp J<3 by linarith) (lt_min et ek))
  have e1 := Real.one_lt_exp_iff.mpr jpos
  have s3 := su.trans_le (min_le_left ..)
  have st := (su.trans_le (min_le_right ..)).trans_le (min_le_left ..)
  have sk := (su.trans_le (min_le_right ..)).trans_le (min_le_right ..)
  refine ⟨threeEleventhsCoefficient s,?_⟩
  apply dyadic_chen_three_elevenths_of_log_margin primeLevel tripleLevel (s:=s)
    (by linarith) s3 (by linarith) (by linarith)
  apply (Real.lt_log_iff_exp_lt (by linarith : 0<s-1)).mpr
  change Real.exp J<s-1
  linarith


end
end Erdos287PrimeTheory.ParameterizedChen
