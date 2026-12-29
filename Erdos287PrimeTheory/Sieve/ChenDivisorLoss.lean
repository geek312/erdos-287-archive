import Erdos287PrimeTheory.Sieve.RoughApplications
import Erdos287PrimeTheory.DyadicChen
import ChenTheorem.Lemma9.LinearSieve.SecondInterval
import ChenTheorem.Lemma9.LinearSieve.MidPrimeSumLimit

/-! The ordinary divisor loss in Chen's inequality. A selected large prime
can be recovered from the progression modulus because every factor of the
remaining Rosser divisor belongs to the small primorial. -/

open Finset Filter Chen.LinearSieve Erdos287PrimeTheory.RoughSieve
open Erdos287SquareDivisors Erdos287Medium
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

def divisorPairs (P : Finset ℕ) (y Q : ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ (RoughSieve.primorial y).divisors).filter fun a => a.1 * a.2 ≤ Q

theorem largePrime_coprime_divisor {p y d : ℕ} (hp : p.Prime) (hpy : y < p)
    (hd : d ∈ (RoughSieve.primorial y).divisors) : p.Coprime d := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hm := h.trans (Nat.mem_divisors.mp hd).1
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hm
  have he := (Nat.prime_dvd_prime_iff_eq hp (primes hq)).mp hpq
  have hs := (sizes hq).2
  omega

private theorem pair_mem {P : Finset ℕ} {y Q p d : ℕ} :
    (p, d) ∈ divisorPairs P y Q ↔ p ∈ P ∧ d ∈ (RoughSieve.primorial y).divisors ∧ p*d ≤ Q := by
  simp [divisorPairs, and_assoc]

theorem modulus_injective {P : Finset ℕ} {y Q : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < p) :
    Set.InjOn (fun a : ℕ × ℕ => a.1*a.2) (divisorPairs P y Q : Set (ℕ × ℕ)) := by
  rintro ⟨p,d⟩ ha ⟨r,e⟩ hb heq
  obtain ⟨hp, hd, _⟩ := pair_mem.mp ha
  obtain ⟨hr, he, _⟩ := pair_mem.mp hb
  change p*d = r*e at heq
  have hp₀ := (hP p hp).1
  have hpe := largePrime_coprime_divisor hp₀ (hP p hp).2 he
  have hpr : p ∣ r := (hp₀.dvd_mul.mp (heq ▸ dvd_mul_right p d)).resolve_right
    (hp₀.coprime_iff_not_dvd.mp hpe)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp₀ (hP r hr).1).mp hpr
  congr 1
  exact Nat.eq_of_mul_eq_mul_left hp₀.pos heq

/-- The entire sum of absolute progression remainders is bounded by one
copy of the BV sum for all moduli at the chosen level. -/
theorem sum_pair_error {N y Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < p) :
    (∑ a ∈ divisorPairs P y Q, errorAP N (a.1*a.2)) ≤
      ∑ b ∈ Icc 1 Q, errorAP N b := by
  let f := fun a : ℕ × ℕ => a.1*a.2
  have sub : (divisorPairs P y Q).image f ⊆ Icc 1 Q := by
    intro b hb
    obtain ⟨⟨p,d⟩, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨hp, hd, hQ⟩ := pair_mem.mp ha
    exact mem_Icc.mpr ⟨Nat.mul_pos (hP p hp).1.pos (Nat.pos_of_mem_divisors hd), hQ⟩
  have hi : (∑ b ∈ (divisorPairs P y Q).image f, errorAP N b) = (∑ a ∈ divisorPairs P y Q, errorAP N (a.1*a.2)) := sum_image (modulus_injective hP)
  apply le_trans (le_of_eq hi.symm)
  exact sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => errorAP_nonneg N b)

theorem averaged_divisor_bv {β η : ℝ} (hβ : 0 < β) (hβ' : β < 1/2) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (y : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ y < p) →
      (∑ a ∈ divisorPairs P y ⌊(N : ℝ)^β⌋₊, errorAP N (a.1*a.2)) ≤ η*N/Real.log N := by
  filter_upwards [dyadic_bv_remainder hβ hβ' hη] with N hN
  exact fun _ _ hP => (sum_pair_error hP).trans hN

def upperWeight (y : ℕ) (L : ℝ) :=
  rosserCoefficient (oddPrimes y) (y+1) true L

/-- Logarithmically weighted primes in a single ordinary-divisor row. -/
def divisorRow (N y p : ℕ) : ℝ := ∑ q ∈ dyadicPrimes N,
  if p ∣ companion q ∧ (RoughSieve.primorial y).Coprime (companion q) then Real.log q else 0

private theorem pointwise_upper (y : ℕ) (L : ℝ) (m : ℕ) :
    (if (RoughSieve.primorial y).Coprime m then 1 else 0) ≤
      ∑ d ∈ (RoughSieve.primorial y).divisors, if d ∣ m then upperWeight y L d else 0 := by
  have M0 : RoughSieve.primorial y ≠ 0 := by
    have ho := odd_primorial y
    rintro h; simp [h] at ho
  rw [← Finset.sum_filter]
  have hs : (RoughSieve.primorial y).divisors.filter (· ∣ m) =
      (Nat.gcd (RoughSieve.primorial y) m).divisors := by
    ext d
    have hg : Nat.gcd (RoughSieve.primorial y) m ≠ 0 := by simp [M0]
    simp [Nat.mem_divisors, hg, M0, Nat.dvd_gcd_iff]
  rw [hs]
  exact rosserCoefficient_isUpperMoebius (oddPrimes y) (fun _ => primes) (y+1) L _

theorem divisorRow_le_polynomial (N y p : ℕ) (hp : p.Prime) (hpy : y < p) (L : ℝ) :
    divisorRow N y p ≤ ∑ d ∈ (RoughSieve.primorial y).divisors,
      upperWeight y L d * progressionMass N (p*d) := by
  unfold divisorRow progressionMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q hq
  have hlog := Real.log_natCast_nonneg q
  by_cases hpq : p ∣ companion q
  · have same (d : ℕ) (hd : d ∈ (RoughSieve.primorial y).divisors) :
        p*d ∣ companion q ↔ d ∣ companion q :=
      ⟨fun h => (dvd_mul_left d p).trans h,
       fun h => (largePrime_coprime_divisor hp hpy hd).mul_dvd_of_dvd_of_dvd hpq h⟩
    have times := mul_le_mul_of_nonneg_right (pointwise_upper y L (companion q)) hlog
    rw [sum_mul] at times
    apply le_trans _ (times.trans_eq ?_)
    · by_cases hc : (RoughSieve.primorial y).Coprime (companion q) <;> simp [hpq, hc]
    · apply sum_congr rfl
      intro d hd
      change (if d ∣ companion q then _ else _) * _ = _ * (if p*d ∣ companion q then _ else _)
      by_cases h : d ∣ companion q
      · simp [h, (same d hd).mpr h]
      · simp [h, mt (same d hd).mp h]
  · rw [if_neg (fun h => hpq h.1), sum_eq_zero]
    intro d _
    rw [if_neg (fun h => hpq ((dvd_mul_right p d).trans h)), mul_zero]

/-- Summing the actual upper Rosser main terms gives a single total BV error,
uniformly in the chosen large primes and the small sieve cutoff. -/
theorem divisorRows_le_main {N y Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ 2 < p ∧ p < Q) :
    (∑ p ∈ P, divisorRow N y p) ≤
      (N : ℝ) / 2 * (∑ p ∈ P, primeDensity p *
        rosserEval (oddPrimes y) primeDensity (y+1) true ((Q : ℝ) / p)) +
      ∑ b ∈ Icc 1 Q, errorAP N b := by
  let M := (RoughSieve.primorial y).divisors
  let L := fun p : ℕ => (Q : ℝ) / p
  let R := fun p d : ℕ => upperWeight y (L p) d *
    (progressionMass N (p*d) - (N : ℝ) / 2 * primeDensity (p*d))
  have main (p : ℕ) (hp : p ∈ P) :
      (∑ d ∈ M, upperWeight y (L p) d * progressionMass N (p*d)) =
      (N : ℝ)/2 * (primeDensity p * rosserEval (oddPrimes y) primeDensity (y+1) true (L p)) +
        ∑ d ∈ M, R p d := by
    rw [← rosser_main_sum (oddPrimes y) (fun _ => primes) _ _ _ primeDensity density_mult]
    rw [show (∏ p ∈ oddPrimes y, p).divisors = M from rfl]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    dsimp only [R]
    rw [density_mult.map_mul_of_coprime (largePrime_coprime_divisor (hP p hp).1 (hP p hp).2.1 hd)]
    unfold upperWeight
    ring
  have herr : (∑ p ∈ P, ∑ d ∈ M, R p d) ≤ ∑ b ∈ Icc 1 Q, errorAP N b := by
    rw [← sum_product']
    apply le_trans _ (sum_pair_error (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩))
    unfold divisorPairs
    rw [sum_filter]
    apply sum_le_sum
    rintro ⟨p,d⟩ hp
    obtain ⟨hp,hd⟩ := mem_product.mp hp
    obtain ⟨hp₀, hpy, hp₂, hpQ⟩ := hP p hp
    dsimp only
    by_cases hq : p*d ≤ Q
    · rw [if_pos hq]
      have ho := (hp₀.odd_of_ne_two (by omega)).mul
        (Odd.of_dvd_nat (odd_primorial y) (Nat.mem_divisors.mp hd).1)
      unfold R
      refine (le_abs_self _).trans ?_
      rw [abs_mul, errorAP, if_pos ho, primeDensity_apply]
      simp only [← div_eq_mul_inv]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_rosserCoefficient_le_one _ _ _ _ _)
    · rw [if_neg hq]
      have hr : (0 : ℝ) < p := by exact_mod_cast hp₀.pos
      have hL : 1 < L p := (one_lt_div hr).mpr (by exact_mod_cast hpQ)
      have hD : L p ≤ d := (div_le_iff₀ hr).mpr (by
        rw [mul_comm]
        exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hq)))
      have zero := rosserCoefficient_eq_zero_of_level (oddPrimes y) (fun _ => primes) (y+1) true (L p) hL d hD
      simp only [R, upperWeight, zero, zero_mul, le_refl]
  calc
    _ ≤ ∑ p ∈ P, ∑ d ∈ M, upperWeight y (L p) d * progressionMass N (p*d) :=
      sum_le_sum fun p hp => divisorRow_le_polynomial N y p (hP p hp).1 (hP p hp).2.1 (L p)
    _ = _ := by rw [sum_congr rfl main, sum_add_distrib, ← mul_sum]
    _ ≤ _ := add_le_add_right herr _

def ordinaryBand (N : ℕ) : Finset ℕ :=
  (Icc 3 (2*N)).filter fun p => p.Prime ∧ 2*N ≤ p^10 ∧ p^3 < 2*N

theorem charge_primeFactors (X m : ℕ) :
    charge X m = (m.primeFactors.filter (fun p => p^3 < X)).card := by
  let l := m.primeFactorsList.dedup
  change l.length - l.countP (fun p => decide (X ≤ p^3)) = _
  have count (l : List ℕ) : l.length = l.countP (fun p => decide (X ≤ p^3)) +
      (l.filter (fun p => decide (p^3 < X))).length := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      by_cases h : X ≤ p^3 <;> simp [Nat.lt_of_not_ge, not_lt_of_ge, *] <;> omega
  have h := count l
  have he : l.length - l.countP (fun p => decide (X ≤ p^3)) =
      (l.filter (fun p => decide (p^3 < X))).length := by omega
  rw [he, ← List.toFinset_card_of_nodup (l := l.filter (fun p => decide (p^3 < X)))
    (m.primeFactorsList.nodup_dedup.filter _)]
  congr 1
  ext p
  simp [l, ← Nat.toFinset_factors]

private theorem charge_band {N q : ℕ} (hq : q ∈ roughPrimes N) :
    charge (2*N) (companion q) = ((ordinaryBand N).filter (· ∣ companion q)).card := by
  obtain ⟨hqI, hrough⟩ := mem_filter.mp hq
  obtain ⟨hI, hprime⟩ := mem_filter.mp hqI
  obtain ⟨_, hqN⟩ := mem_Ioc.mp hI
  have hq2 := hprime.two_le
  have hm : 0 < companion q := by unfold companion; omega
  rw [charge_primeFactors]
  congr 1
  ext p
  constructor
  · intro h
    obtain ⟨hpm, hhigh⟩ := mem_filter.mp h
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hpm
    have hpl := (Nat.mem_primeFactorsList hm.ne').mpr ⟨hp,hdiv⟩
    have hlow := of_decide_eq_true ((List.all_eq_true.mp hrough) p hpl)
    have hne : p ≠ 2 := by rintro rfl; obtain ⟨k,hk⟩ := hdiv; unfold companion at hk; omega
    have h3 := hp.two_le
    have hle := Nat.le_of_dvd hm hdiv
    have hmc : companion q ≤ 2*N := by unfold companion; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle.trans hmc⟩,hp,hlow,hhigh⟩,hdiv⟩
  · intro h
    obtain ⟨hband,hdiv⟩ := mem_filter.mp h
    obtain ⟨_, hp, _, hhigh⟩ := mem_filter.mp hband
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv,hm.ne'⟩,hhigh⟩

/-- The unweighted distinct-divisor loss on the actual rough primes is
controlled by the log-weighted divisor rows; the cutoff y may be any integer
strictly below (2N)^(1/10). -/
theorem distinctLoss_le_rows {N y : ℕ} (hN : 2 ≤ N) (hy : y^10 < 2*N) :
    (distinctLoss N : ℝ) * Real.log ((N/2 : ℕ) : ℝ) ≤
      ∑ p ∈ ordinaryBand N, divisorRow N y p := by
  have sub : roughPrimes N ⊆ dyadicPrimes N := by
    intro q hq
    obtain ⟨hI, hpr⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hh := mem_Ioc.mp hI
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,hh.2⟩,hpr⟩,by omega⟩
  have cop {q : ℕ} (hq : q ∈ roughPrimes N) : (RoughSieve.primorial y).Coprime (companion q) := by
    obtain ⟨hqI, hrough⟩ := mem_filter.mp hq
    have hpr := (mem_filter.mp hqI).2
    have hq2 := hpr.two_le
    have hm : 0 < companion q := by unfold companion; omega
    unfold RoughSieve.primorial
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    apply (primes hp).coprime_iff_not_dvd.mpr
    intro hdiv
    have hmem := (Nat.mem_primeFactorsList hm.ne').mpr ⟨primes hp,hdiv⟩
    have hlow := of_decide_eq_true ((List.all_eq_true.mp hrough) p hmem)
    have hpy := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact (not_le.mpr (lt_of_le_of_lt (Nat.pow_le_pow_left hpy 10) hy)) hlow
  calc
    _ = ∑ q ∈ roughPrimes N, (charge (2*N) (companion q) : ℝ) * Real.log ((N/2 : ℕ) : ℝ) := by
      simp [distinctLoss, sum_mul]
    _ ≤ ∑ q ∈ roughPrimes N, (charge (2*N) (companion q) : ℝ) * Real.log q := by
      apply sum_le_sum
      intro q hq
      have hqgt := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0 < N/2 by omega))
        (by exact_mod_cast hqgt.le)) (Nat.cast_nonneg _)
    _ = ∑ q ∈ roughPrimes N, ∑ p ∈ ordinaryBand N,
        if p ∣ companion q ∧ (RoughSieve.primorial y).Coprime (companion q) then Real.log q else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [charge_band hq]
      rw [← sum_filter]
      have he : ((ordinaryBand N).filter fun p => p ∣ companion q ∧
          (RoughSieve.primorial y).Coprime (companion q)) =
          ((ordinaryBand N).filter (· ∣ companion q)) :=
        filter_congr fun _ _ => ⟨And.left, fun h => ⟨h,cop hq⟩⟩
      rw [he, sum_const, nsmul_eq_mul]
    _ = _ := sum_comm
    _ ≤ ∑ p ∈ ordinaryBand N, divisorRow N y p := by
      apply sum_le_sum
      intro p _
      exact sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => by split <;> positivity)

/-- Explicit second-interval correction in the continuous density for the
ordinary divisor loss, with t = log p / log(2N). -/
theorem ordinary_profile {t : ℝ} (ht : 1/10 ≤ t) (ht' : t ≤ 1/3) :
    upperLinearSieveFunction (5 - 10*t) / t =
      (2 * Real.exp Real.eulerMascheroniConstant / 10) *
      ((1 + (if t ≤ 1/5 then sieveSecondIntegral (5 - 10*t) else 0)) /
        (t * (1/2 - t))) := by
  by_cases h : t ≤ 1/5
  · rw [if_pos h, upperLinearSieveFunction_second _ (by linarith) (by linarith),
      linearSieveInitialConstant_eq_two_exp_eulerMascheroni]
    rw [show 5-10*t = 10*(1/2 - t) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [if_neg h, upperLinearSieveFunction_initial_calibrated _ (by linarith) (by linarith)]
    rw [show 5-10*t = 10*(1/2 - t) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- All selected primes are below the BV cutoff throughout the band. -/
private theorem band_below_level {β : ℝ} (hβ : 1/3 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ ordinaryBand N, p < ⌊(N : ℝ)^β⌋₊ := by
  have castLim := tendsto_natCast_atTop_atTop (R := ℝ)
  have power := (tendsto_rpow_atTop (by linarith : 0 < β)).comp castLim
  have gap := (tendsto_rpow_atTop (by linarith : 0 < 3*β-1)).comp castLim
  filter_upwards [power.eventually_ge_atTop 2, gap.eventually_ge_atTop 16,
    eventually_gt_atTop (0 : ℕ)] with N hbase hgap hn
  change 2 ≤ (N : ℝ)^β at hbase
  change 16 ≤ (N : ℝ)^(3*β-1) at hgap
  have hnr : (0 : ℝ) < N := by exact_mod_cast hn
  have hf : (N : ℝ)^β/2 ≤ (⌊(N : ℝ)^β⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ)^β)]
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ)^β/2) hf 3
  have hprod := mul_le_mul_of_nonneg_right hgap hnr.le
  have heq : ((N : ℝ)^β)^3 = (N : ℝ)^(3*β-1) * N := by
    calc
      _ = (N : ℝ)^(β*(3:ℕ)) := (Real.rpow_mul_natCast hnr.le β 3).symm
      _ = (N : ℝ)^((3*β-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hnr, Real.rpow_one]
  have hbig : 2*N ≤ ⌊(N : ℝ)^β⌋₊^3 := by
    exact_mod_cast (show 2*(N : ℝ) ≤ (⌊(N : ℝ)^β⌋₊ : ℝ)^3 by nlinarith only [hprod,hcube,heq])
  intro p hp
  have hh := (mem_filter.mp hp).2.2.2
  by_contra!
  exact (not_le.mpr hh) (hbig.trans (Nat.pow_le_pow_left this 3))

/-- The discrete ordinary Chen loss on the dyadic block, with every
progression remainder already absorbed into an arbitrarily small error on
the log-weighted scale. -/
theorem distinctLoss_upper_rosser {β η : ℝ} (hβ : 1/3 < β) (hβ' : β < 1/2) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℕ, y^10 < 2*N →
      (distinctLoss N : ℝ) * Real.log ((N/2 : ℕ) : ℝ) ≤
      (N : ℝ)/2 * (∑ p ∈ ordinaryBand N, primeDensity p *
        rosserEval (oddPrimes y) primeDensity (y+1) true ((⌊(N : ℝ)^β⌋₊ : ℝ)/p)) +
        η*N/Real.log N := by
  filter_upwards [band_below_level hβ, dyadic_bv_remainder (by linarith : 0 < β) hβ' hη,
    eventually_ge_atTop (2 : ℕ)] with N hband hBV hN
  intro y hy
  have primeBand (p : ℕ) (hp : p ∈ ordinaryBand N) :
      p.Prime ∧ y < p ∧ 2 < p ∧ p < ⌊(N : ℝ)^β⌋₊ := by
    obtain ⟨hI,hp', hlo, _⟩ := mem_filter.mp hp
    have hpy : y < p := by
      by_contra!
      exact (not_le.mpr hy) (hlo.trans (Nat.pow_le_pow_left this 10))
    exact ⟨hp', hpy, (mem_Icc.mp hI).1, hband p hp⟩
  exact (distinctLoss_le_rows hN hy).trans ((divisorRows_le_main primeBand).trans (add_le_add_right hBV _))

private theorem ordinaryBand_eq_mid {N : ℕ} (hN : 1024 ≤ N) :
    ordinaryBand N = _root_.Chen.midPrimes (2*N) := by
  have lo (p : ℕ) : ((2*N : ℕ) : ℝ)^(1/10 : ℝ) < p ↔ 2*N < p^10 := by
    rw [one_div, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    simp only [Real.rpow_ofNat]
    norm_cast
  have hi (p : ℕ) : (p : ℝ) ≤ ((2*N : ℕ) : ℝ)^(1/3 : ℝ) ↔ p^3 ≤ 2*N := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    simp only [Real.rpow_ofNat]
    norm_cast
  have ne (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (k : ℕ) : p^k ≠ 2*N := by
    intro h
    have ho := (hp.odd_of_ne_two hp₂).pow (n := k)
    rw [h] at ho
    obtain ⟨k, hk⟩ := ho
    omega
  ext p
  simp only [ordinaryBand, _root_.Chen.midPrimes, mem_filter, mem_Icc, mem_range, lo, hi]
  constructor
  · rintro ⟨⟨h3, hm⟩,hp,hlo,hhi⟩
    exact ⟨by omega,hp,lt_of_le_of_ne hlo (Ne.symm (ne p hp (by omega) 10)),hhi.le⟩
  · rintro ⟨hm,hp,hlo,hhi⟩
    have hp₂ : p ≠ 2 := by rintro rfl; norm_num at hlo; omega
    exact ⟨⟨by have := hp.two_le; omega,by omega⟩,hp,hlo.le,lt_of_le_of_ne hhi (ne p hp hp₂ 3)⟩

/-- Abel summation on the actual divisor band, including the totient density.
At X = 2N an odd prime power cannot equal either even endpoint. -/
theorem tendsto_ordinary_profile_sum (a : ℝ) (ha : 29/60 < a) :
    Tendsto (fun N : ℕ => ∑ p ∈ ordinaryBand N, primeDensity p *
      upperLinearSieveFunction (10*a-10*(Real.log p / Real.log (2*(N:ℝ))))) atTop
      (𝓝 (∫ t in (1/10:ℝ)..(1/3), upperLinearSieveFunction (10*a-10*t)/t)) := by
  have hmul : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
  apply ((tendsto_upperSieveMidPrimeSum a ha).comp hmul).congr'
  filter_upwards [eventually_ge_atTop (1024 : ℕ)] with N hN
  change upperSieveMidPrimeSum a (2*N) = _
  rw [ordinaryBand_eq_mid hN]
  unfold upperSieveMidPrimeSum
  apply sum_congr rfl
  intro p _
  simp [upperSievePrimeWeight, _root_.Chen.normalizedLog, primeDensity_apply, div_eq_mul_inv, mul_comm]

theorem continuousAt_ordinary_integral :
    ContinuousAt (fun a : ℝ => ∫ t in (1/10:ℝ)..(1/3),
      upperLinearSieveFunction (10*a-10*t)/t) (1/2) :=
  continuousAt_weightedSieveIntegral_half

private theorem secondIntegral_eq_j {t : ℝ} (ht : t ≤ 1/5) :
    sieveSecondIntegral (5-10*t) = jCorrection (2-10*t) := by
  have h0 : 0 ≤ 2-10*t := by linarith
  unfold sieveSecondIntegral jCorrection
  rw [max_eq_right h0]
  have shift := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := 2-10*t) (fun v : ℝ => Real.log (v-1)/v) 2
  rw [zero_add, show 2-10*t+2 = 5-10*t-1 by ring] at shift
  rw [← shift]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le h0] at hx
  simp only [jKernel, max_eq_right hx.1]
  rw [show x+2-1 = 1+x by ring, add_comm x 2]

theorem ordinary_integral_eq :
    (∫ t in (1/10:ℝ)..(1/3), upperLinearSieveFunction (5-10*t)/t) =
      (2*Real.exp Real.eulerMascheroniConstant/10) *
      (∫ t in (1/10:ℝ)..(1/3), (1+jCorrection (2-10*t))/(t*(1/2-t))) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (1/10:ℝ) ≤ 1/3)] at ht
  beta_reduce
  rw [ordinary_profile ht.1 ht.2]
  by_cases h : t ≤ 1/5
  · rw [if_pos h, secondIntegral_eq_j h]
  · rw [if_neg h]
    simp [jCorrection, max_eq_left (show 2-10*t ≤ 0 by linarith)]

end
end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.Chen.averaged_divisor_bv
#print axioms Erdos287PrimeTheory.Chen.distinctLoss_upper_rosser
#print axioms Erdos287PrimeTheory.Chen.tendsto_ordinary_profile_sum
#print axioms Erdos287PrimeTheory.Chen.ordinary_integral_eq
