import Erdos287PrimeTheory.Sieve.RoughDistribution
import ChenTheorem.Lemma9.LinearSieve.RosserSieve
import ChenTheorem.Lemma9.LinearSieve.DensityInterval

/-! Passing the actual finite Rosser polynomial to prime counts on a dyadic
block for the shift `2q-1`. The progression error is paid once per modulus. -/

open Filter Finset Chen.LinearSieve Erdos287SquareDivisors Erdos287Medium
open scoped Topology Classical
namespace Erdos287PrimeTheory.RoughSieve
noncomputable section

def oddPrimes (z : ℕ) := (Icc 3 z).filter Nat.Prime

def primorial (z : ℕ) := ∏ p ∈ oddPrimes z, p

/-- Counts primes in the dyadic block whose companion avoids all primes ≤z.
The companion is odd, so 2 can be omitted from the primorial. -/
def count (N z : ℕ) : ℕ :=
  ((dyadicPrimes N).filter (fun q => (primorial z).Coprime (2*q-1))).card

lemma primes {z p : ℕ} (hp : p ∈ oddPrimes z) : p.Prime := (mem_filter.mp hp).2
lemma sizes {z p : ℕ} (hp : p ∈ oddPrimes z) : 2 < p ∧ p < z+1 := by
  have h := mem_Icc.mp (mem_filter.mp hp).1
  omega

lemma odd_primorial (z : ℕ) : Odd (primorial z) := by
  unfold primorial
  apply Finset.prod_induction _ Odd (fun _ _ a b => a.mul b) odd_one
  intro p hp
  exact (primes hp).odd_of_ne_two (by have := (sizes hp).1; omega)

lemma density_mult : primeDensity.IsMultiplicative := by
  constructor
  · simp
  · intro m n hm
    simp [Nat.totient_mul hm, mul_inv_rev, mul_comm]

def weight (z : ℕ) (D : ℝ) := rosserCoefficient (oddPrimes z) (z+1) false D

theorem pointwise (z : ℕ) (D : ℝ) (m : ℕ) :
    (∑ d ∈ (primorial z).divisors, if d ∣ m then weight z D d else 0) ≤
      if (primorial z).Coprime m then 1 else 0 := by
  have oddM := odd_primorial z
  have hM : primorial z ≠ 0 := by
    intro h; simpa [h] using oddM
  have hl := rosserCoefficient_isLowerMoebius (oddPrimes z) (fun _ => primes) (z+1)
    (fun _ hp => (sizes hp).2) D
  rw [← Finset.sum_filter]
  have hset : (primorial z).divisors.filter (· ∣ m) = (Nat.gcd (primorial z) m).divisors := by
    ext d
    have hn : Nat.gcd (primorial z) m ≠ 0 := by simp [hM]
    constructor
    · intro hd
      obtain ⟨ha,hb⟩ := mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp ha).1 hb,hn⟩
    · intro hd
      obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hM⟩,hb⟩
  rw [hset]
  exact hl _ (Nat.gcd_dvd_left _ _)

private theorem signed_upper (N z : ℕ) (D : ℝ) :
    (∑ d ∈ (primorial z).divisors, weight z D d * progressionMass N d) ≤
      (count N z:ℝ)*Real.log N := by
  calc
    _ = ∑ q ∈ dyadicPrimes N,
        (∑ d ∈ (primorial z).divisors, if d ∣ 2*q-1 then weight z D d else 0)*Real.log q := by
      simp only [progressionMass,Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      exact sum_comm
    _ ≤ ∑ q ∈ dyadicPrimes N, if (primorial z).Coprime (2*q-1) then Real.log N else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hI,pr⟩ := mem_filter.mp (mem_filter.mp hq).1
      have qle := (mem_Icc.mp hI).2
      have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast pr.one_le)
      have h := mul_le_mul_of_nonneg_right (pointwise z D (2*q-1)) hlog
      split_ifs at h ⊢ with hr
      · simpa only [one_mul] using h.trans (by
          simpa only [one_mul] using Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast qle))
      · simpa only [zero_mul] using h
    _ = _ := by rw [← Finset.sum_filter]; simp [count]

/-- Exact finite transfer. The absolute BV discrepancies are summed once
over moduli no larger than `Q`, independently of the size of the primorial. -/
theorem count_times_log {N z Q : ℕ} {D : ℝ} (hD : 1 < D) (hQ : D < (Q:ℝ)+1) :
    (N:ℝ)/2*rosserEval (oddPrimes z) primeDensity (z+1) false D -
      (∑ d ∈ Icc 1 Q, errorAP N d) ≤ (count N z:ℝ)*Real.log N := by
  have main := rosser_main_sum (oddPrimes z) (fun _ => primes) (z+1) false D primeDensity density_mult
  change (∑ d ∈ (primorial z).divisors, weight z D d * primeDensity d) = _ at main
  have hsum : |(∑ d ∈ (primorial z).divisors, weight z D d*progressionMass N d) -
      (N:ℝ)/2*rosserEval (oddPrimes z) primeDensity (z+1) false D| ≤
      ∑ d ∈ Icc 1 Q, errorAP N d := by
    rw [← main,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    let S := (primorial z).divisors.filter (· ≤ Q)
    have inc : S ⊆ Icc 1 Q := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg inc (fun d _ _ => errorAP_nonneg N d))
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro d hd
    by_cases hdQ : d ≤ Q
    · rw [if_pos hdQ]
      have ho := Odd.of_dvd_nat (odd_primorial z) (Nat.mem_divisors.mp hd).1
      rw [show weight z D d*progressionMass N d - (N:ℝ)/2*(weight z D d*primeDensity d) =
          weight z D d*(progressionMass N d-(N:ℝ)/2/d.totient) by rw [primeDensity_apply]; ring,
        abs_mul,errorAP,if_pos ho]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_rosserCoefficient_le_one _ _ _ _ _)
    · have h0 := rosserCoefficient_eq_zero_of_level (oddPrimes z) (fun _ => primes) (z+1) false D hD d
        (hQ.le.trans (by exact_mod_cast (show Q+1 ≤ d by omega)))
      simp [weight,h0,hdQ]
  have hlow := (abs_le.mp hsum).1
  linarith [signed_upper N z D]

/-- A lower bound for the actual finite polynomial on the N/log N scale
gives a lower bound for the unweighted rough count. Only the polynomial
estimate is an input: BV pays all progression remainders. -/
theorem count_of_polynomial {β A η : ℝ} (hβ : 0 < β) (hβ' : β < 1/2) (hη : 0 < η)
    (z : ℕ → ℕ) (D : ℕ → ℝ) (hD : ∀ᶠ N : ℕ in atTop, 1 < D N ∧ D N ≤ (N:ℝ)^β)
    (hpoly : ∀ᶠ N : ℕ in atTop, 2*A ≤
      rosserEval (oddPrimes (z N)) primeDensity (z N+1) false (D N)*Real.log N) :
    ∀ᶠ N : ℕ in atTop, (A-η)*N/(Real.log N)^2 ≤ (count N (z N):ℝ) := by
  filter_upwards [dyadic_bv_remainder hβ hβ' hη,hD,hpoly,eventually_gt_atTop (1:ℕ)] with N err lev mass hn
  have L := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hw := count_times_log (N:=N) (z:=z N) lev.1 (lev.2.trans_lt (Nat.lt_floor_add_one _))
  have hlow := (sub_le_sub_left err _).trans hw
  have h := mul_le_mul_of_nonneg_right hlow L.le
  rw [sub_mul,div_mul_cancel₀ _ L.ne'] at h
  apply (div_le_iff₀ (sq_pos_of_pos L)).mpr
  nlinarith only [h,mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α:=ℝ) N)]

end
end Erdos287PrimeTheory.RoughSieve
