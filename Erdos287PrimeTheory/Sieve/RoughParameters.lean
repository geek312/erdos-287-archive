import Erdos287PrimeTheory.Sieve.RoughApplications
import Erdos287PrimeTheory.Vendor.RoughNormalization

/-! Level support and absolute normalization for the polynomial cutoff. -/
open Filter Finset Chen.LinearSieve
open scoped Topology Classical
namespace Erdos287PrimeTheory.RoughSieve
noncomputable section

def rootCutoff (k N : ℕ) : ℕ := ⌊(2*(N:ℝ))^(1/(k:ℝ))⌋₊

def sieveLevel (k : ℕ) (s : ℝ) (N : ℕ) : ℝ := (rootCutoff k N:ℝ)^s

theorem le_rootCutoff_iff {k : ℕ} (hk : 0 < k) (N p : ℕ) : p ≤ rootCutoff k N ↔ p^k ≤ 2*N := by
  unfold rootCutoff
  rw [Nat.le_floor_iff (by positivity),one_div,Real.le_rpow_inv_iff_of_pos
    (Nat.cast_nonneg p) (by positivity) (by exact_mod_cast hk),Real.rpow_natCast]
  norm_cast

/-- Exact interpretation of the primorial count on the original dyadic prime
block. The condition on every prime factor is equivalent to strict roughness. -/
theorem count_root_eq (k N : ℕ) (hk : 0 < k) :
    count N (rootCutoff k N) = ((Erdos287SquareDivisors.dyadicPrimes N).filter
      (fun q => ∀ p : ℕ, p.Prime → p^k ≤ 2*N → ¬ p ∣ 2*q-1)).card := by
  unfold count
  congr 1
  apply Finset.filter_congr
  intro q hq
  have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
  have hpos := hq'.pos
  unfold primorial
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp hpk hdiv
    have hne : p ≠ 2 := by rintro rfl; obtain ⟨v,hv⟩ := hdiv; omega
    have hpz := (le_rootCutoff_iff hk N p).2 hpk
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    exact hp.coprime_iff_not_dvd.mp (h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,hpz⟩,hp⟩)) hdiv
  · intro h p hp
    have hprime := primes hp
    have hpz := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact hprime.coprime_iff_not_dvd.mpr (h p hprime ((le_rootCutoff_iff hk N p).1 hpz))

theorem cutoff_tendsto (k : ℕ) (hk : 0 < k) : Tendsto (rootCutoff k) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply (tendsto_rpow_atTop (show (0:ℝ)<1/k by positivity)).comp
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)

/-- A fixed positive gap between the two exponents absorbs the constant 2 in
the upper endpoint and any integral rounding of the sieve cutoff. -/
theorem level_supported (k : ℕ) {s β : ℝ} (hs : 0 < s) (hβ : (1/(k:ℝ))*s < β) :
    ∀ᶠ N : ℕ in atTop, sieveLevel k s N ≤ (N:ℝ)^β := by
  let a : ℝ := (1/(k:ℝ))*s
  have ha : 0 < β-a := sub_pos.mpr hβ
  have h := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((2:ℝ)^a)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hb hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  change (2:ℝ)^a ≤ (N:ℝ)^(β-a) at hb
  calc
    sieveLevel k s N ≤ ((2*(N:ℝ))^(1/(k:ℝ)))^s :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hs.le
    _ = (2:ℝ)^a * (N:ℝ)^a := by rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hp.le]
    _ ≤ (N:ℝ)^(β-a)*(N:ℝ)^a := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [← Real.rpow_add hp,sub_add_cancel]

theorem level_gt_one (k : ℕ) (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, 1 < sieveLevel k s N := by
  filter_upwards [(cutoff_tendsto k hk).eventually_gt_atTop 1] with N hn
  exact Real.one_lt_rpow (by exact_mod_cast hn) hs

private theorem product_eq (z : ℕ) :
    sieveProduct (oddPrimes z) primeDensity (z+1) = Erdos287RosserProduct.euler 2 z := by
  have inc : oddPrimes z ⊆ range (z+1) := fun p hp =>
    mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)
  have boxes : oddPrimes z = (Ioc 2 z).filter Nat.Prime := by
    ext p
    constructor
    · intro hp
      obtain ⟨hb,pr⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_Icc.mp hb
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,b⟩,pr⟩
    · intro hp
      obtain ⟨hb,pr⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_Ioc.mp hb
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,pr⟩
  calc
    _ = ∏ p ∈ range (z+1), (if p ∈ oddPrimes z then 1-primeDensity p else 1) := by
      apply prod_congr rfl
      intro p _
      split_ifs <;> simp
    _ = ∏ p ∈ oddPrimes z, (1-primeDensity p) := by rw [prod_ite_mem,inter_eq_right.mpr inc]
    _ = _ := by
      rw [boxes]
      apply prod_congr rfl
      intro p hp
      have pr := (mem_filter.mp hp).2
      simp [Nat.totient_prime pr,Nat.cast_sub pr.one_le,one_div]

/-- Absolute normalization of the actual donor product at the odd primes. -/
theorem product_lower : ∀ᶠ z : ℕ in atTop, (1315/1000:ℝ)*Real.exp (-Real.eulerMascheroniConstant) ≤
    sieveProduct (oddPrimes z) primeDensity (z+1)*Real.log z := by
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have e : 0 < E := Real.exp_pos _
  have H := Erdos287WeightNormalization.ordinary_limit.eventually_const_lt (show (999/1000:ℝ)*E < E by linarith)
  filter_upwards [H,eventually_ge_atTop (997:ℕ)] with z hz h997
  have hc : (659/1000:ℝ) < (Erdos287RefinedConstants.product z:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr (Erdos287RefinedConstants.product_lower h997)
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
    exact h
  change (999/1000:ℝ)*E < Erdos287WeightNormalization.ordinary z * Real.log z at hz
  rw [product_eq,Erdos287WeightNormalization.product_identity (by omega)]
  have hm := mul_le_mul hc.le hz.le (by positivity) (show 0 ≤ (Erdos287RefinedConstants.product z:ℝ) by linarith)
  change (1315/1000:ℝ)*E ≤ _
  nlinarith only [hm,e]

/-- The finite rational twin-prime products converge to the very same
constant used in the Möbius duality. -/
theorem twin_product_limit : Tendsto (fun z : ℕ => (Erdos287RefinedConstants.product z:ℝ))
    atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) := by
  let F (p : ℕ) : ℝ := if 3 ≤ p ∧ p.Prime then 1-1/((p:ℝ)-1)^2 else 1
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  have prod := ErdosSeriesLimit.local_product.mul (hasProd_ite_eq two (1/2:ℝ))
  have H : HasProd (fun p : Nat.Primes => F p) ((∑' n : ℕ, ErdosSeriesLimit.summand n)*(1/2)) := by
    apply prod.congr_fun
    intro p
    by_cases hp : p = two
    · subst p
      norm_num [F,two,ErdosSeriesLimit.localFactor]
      rfl
    · have hval : (p:ℕ) ≠ 2 := fun hh => hp (Subtype.ext hh)
      have h3 : 3 ≤ (p:ℕ) := by have := p.2.two_le; omega
      simp [F,two,hp,hval,h3,p.2,ErdosSeriesLimit.localFactor]
  rw [ErdosSeriesLimit.signed_sum_eq] at H
  have H' : HasProd F ErdosSeriesLimit.twinPrimeConstant := by
    apply (hasProd_subtype_iff_of_mulSupport_subset (s := {p : ℕ | p.Prime}) (f := F) ?_).mp
    · rw [show 2*ErdosSeriesLimit.twinPrimeConstant*(1/2) = ErdosSeriesLimit.twinPrimeConstant by ring] at H
      exact H
    · intro p h
      by_contra hp
      change ¬ p.Prime at hp
      exact h (by simp [F,hp])
  have h := H'.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards with z
  change (∏ p ∈ range (z+1), F p) = _
  have boxes : (range (z+1)).filter (fun p : ℕ => 3 ≤ p ∧ p.Prime) = (Icc 3 z).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_range,mem_Icc,Nat.lt_succ_iff]
    tauto
  dsimp [F]
  rw [← Finset.prod_filter,boxes]
  unfold Erdos287RefinedConstants.product Erdos287RefinedConstants.factor
  push_cast
  rfl

/-- The exact scale for the all-odd-prime sieve. -/
theorem product_limit : Tendsto (fun z : ℕ => sieveProduct (oddPrimes z) primeDensity (z+1)*Real.log z)
    atTop (𝓝 (2*ErdosSeriesLimit.twinPrimeConstant*Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (twin_product_limit.const_mul 2).mul Erdos287WeightNormalization.ordinary_limit
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with z hz
  rw [product_eq,Erdos287WeightNormalization.product_identity hz]
  ring

end
end Erdos287PrimeTheory.RoughSieve
