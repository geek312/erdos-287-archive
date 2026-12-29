import Erdos287PrimeTheory.Sieve.RoughParameters
import Erdos287PrimeTheory.Sieve.CalibratedRosser

/-! Quantitative fifth- and sixth-root sieve polynomials and the dyadic
sixth-root count for prime q with rough companion 2q-1. -/
open Filter Finset Chen.LinearSieve Erdos287PrimeTheory.ContinuousRosser
open scoped Topology Classical
namespace Erdos287PrimeTheory.RoughSieve
noncomputable section

private theorem normalized_polynomial (k : ℕ) (hk : 0 < k) {s r A : ℝ}
    (hs : 2 < s) (hs3 : s ≤ 3) (hr : 0 < r)
    (hprofile : r < 2*Real.log (s-1)/s)
    (hbudget : A*((1/(k:ℝ))+1/10000) ≤ r*(1315/1000)) :
    ∀ᶠ N : ℕ in atTop, A ≤ rosserEval (oddPrimes (rootCutoff k N)) primeDensity
      (rootCutoff k N+1) false (sieveLevel k s N)*Real.log N := by
  let z := rootCutoff k
  let ε : ℝ := 1/(k:ℝ)+1/10000
  let R (N : ℕ) := rosserEval (oddPrimes (z N)) primeDensity (z N+1) false (sieveLevel k s N)
  let V (N : ℕ) := sieveProduct (oddPrimes (z N)) primeDensity (z N+1)
  let E := Real.exp Real.eulerMascheroniConstant
  have e : 0 < E := Real.exp_pos _
  have hE : E * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    dsimp [E]; rw [← Real.exp_add]; simp
  have hpos : 0 < s := by linarith
  have zlarge := cutoff_tendsto k hk
  have dlarge : Tendsto (sieveLevel k s) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp zlarge)
  have hratio := eventually_ratio_lower (fun n => oddPrimes (z n)) z (sieveLevel k s) hs hs3 dlarge
    (zlarge.eventually_ge_atTop 2) ((parameter_power s).comp zlarge)
    (fun _ _ => primes) (fun _ _ hp => (sizes hp).1)
    (c:=E*r) (by
      unfold lowerInitial
      change E*r < 2*E*Real.log (s-1)/s
      calc
        _ < E*(2*Real.log (s-1)/s) := mul_lt_mul_of_pos_left hprofile e
        _ = _ := by ring)
  have hcap := level_supported k (s:=1) (β:=ε) (by norm_num) (by dsimp [ε]; linarith)
  filter_upwards [hratio,zlarge.eventually product_lower,zlarge.eventually_ge_atTop 2,
    hcap,eventually_gt_atTop (1:ℕ)] with N ratio prod hz cap hn
  change 2 ≤ z N at hz
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hz' : (1:ℝ) < z N := by exact_mod_cast (show 1 < z N by omega)
  have Lz := Real.log_pos hz'
  have Vpos : 0 < V N := primeDensity_sieveProduct_pos _ (fun _ => primes) (fun _ h => (sizes h).1) _
  change E*r ≤ R N/V N at ratio
  have rr := (le_div_iff₀ Vpos).mp ratio
  have Rp : 0 ≤ R N := (mul_nonneg (mul_nonneg e.le hr.le) Vpos.le).trans rr
  change (1315/1000:ℝ) * Real.exp (-Real.eulerMascheroniConstant) ≤ V N*Real.log (z N) at prod
  have invE := mul_le_mul_of_nonneg_left prod (mul_nonneg e.le hr.le)
  have scale := mul_le_mul_of_nonneg_right rr Lz.le
  have lower : r*(1315/1000) ≤ R N*Real.log (z N) := by
    calc
      _ = (E*r)*((1315/1000)*Real.exp (-Real.eulerMascheroniConstant)) := by
        calc
          _ = r*(1315/1000)*(E*Real.exp (-Real.eulerMascheroniConstant)) := by rw [hE,mul_one]
          _ = _ := by ring
      _ ≤ _ := by linarith only [invE,scale]
  change (z N:ℝ)^(1:ℝ) ≤ (N:ℝ)^ε at cap
  rw [Real.rpow_one] at cap
  have logs := Real.log_le_log (by linarith : (0:ℝ) < z N) cap
  rw [Real.log_rpow hp] at logs
  have caplog := mul_le_mul_of_nonneg_left logs Rp
  have eps : 0 < ε := by dsimp [ε]; positivity
  change A ≤ R N*Real.log N
  apply le_of_mul_le_mul_right _ eps
  change A*ε ≤ r*(1315/1000) at hbudget
  linarith only [hbudget,lower,caplog]

/-- A common absolute main term for the fifth-root applications. -/
theorem fifth_polynomial : ∀ᶠ N : ℕ in atTop, 2*(104/100+1/1000:ℝ) ≤
    rosserEval (oddPrimes (rootCutoff 5 N)) primeDensity (rootCutoff 5 N+1) false
      (sieveLevel 5 (999/400) N)*Real.log N := by
  apply normalized_polynomial 5 (by decide) (r:=32/100) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < ((599/400)^2)/2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hl
  norm_num at hl ⊢
  linarith [Real.log_two_gt_d9]

/-- Absolute main term at the sixth-root cutoff and level s=147/50. -/
theorem sixth_polynomial : ∀ᶠ N : ℕ in atTop, 2*(176/100+1/1000:ℝ) ≤
    rosserEval (oddPrimes (rootCutoff 6 N)) primeDensity (rootCutoff 6 N+1) false
      (sieveLevel 6 (147/50) N)*Real.log N := by
  apply normalized_polynomial 6 (by decide) (r:=449/1000) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < (97/50)/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at hl
  norm_num at hl ⊢
  linarith [Real.log_two_gt_d9]

/-- Unconditional sixth-root rough companion count, including the odd-prime
Euler product, the lower linear-sieve polynomial and all BV errors. -/
theorem sixth_count : ∀ᶠ N : ℕ in atTop, (176/100:ℝ)*N/(Real.log N)^2 ≤
    (count N (rootCutoff 6 N):ℝ) := by
  have h := count_of_polynomial (β:=99/200) (A:=176/100+1/1000) (η:=1/1000)
    (by norm_num) (by norm_num) (by norm_num) (rootCutoff 6) (sieveLevel 6 (147/50))
    ((level_gt_one 6 (by decide) (s:=147/50) (by norm_num)).and
      (level_supported 6 (by norm_num) (by norm_num))) sixth_polynomial
  simpa only [add_sub_cancel_right] using h

/-- The sixth-root count in terms of ordinary dyadic primes and the least
prime factor of the companion. -/
theorem sixth_count_minFac : ∀ᶠ N : ℕ in atTop, (176/100:ℝ)*N/(Real.log N)^2 ≤
    ((((Ioc (N/2) N).filter Nat.Prime).filter (fun q => 2*N < (2*q-1).minFac^6)).card:ℝ) := by
  filter_upwards [sixth_count] with N h
  rw [count_root_eq 6 N (by decide)] at h
  have bands : Erdos287SquareDivisors.dyadicPrimes N = (Ioc (N/2) N).filter Nat.Prime := by
    ext q
    simp only [Erdos287SquareDivisors.dyadicPrimes,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_,hN⟩,hp⟩,hq⟩
      exact ⟨⟨by omega,hN⟩,hp⟩
    · rintro ⟨⟨hq,hN⟩,hp⟩
      exact ⟨⟨⟨hp.one_le,hN⟩,hp⟩,by omega⟩
  rw [bands] at h
  convert h using 2
  congr 1
  apply filter_congr
  intro q hq
  have hp := (mem_filter.mp hq).2.two_le
  constructor
  · intro hx p pr hsmall hdiv
    have hmin := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pr.two_le hdiv) 6
    omega
  · intro hx
    by_contra! hsmall
    exact hx _ (Nat.minFac_prime (by omega)) hsmall (Nat.minFac_dvd _)

end
end Erdos287PrimeTheory.RoughSieve

#print axioms Erdos287PrimeTheory.RoughSieve.sixth_count
#print axioms Erdos287PrimeTheory.RoughSieve.sixth_count_minFac
