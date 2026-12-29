import Erdos287.Scheme16SmallTrivial
import Erdos287.Scheme16DivHarmonic

/-! A fixed divisor power costs logarithms only in the Mangoldt mean theorem. -/
namespace Erdos287.Scheme16Small
open Finset Real Filter OAI.LargePrimeGaps
open ArithmeticFunction hiding log
open Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift Scheme13RootReindex
open Scheme13Mertens Scheme15Poly Scheme15Spectral
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem moment {X N : ℕ} (d : ℕ) (nx : N ≤ X) (xp : 0 < X) (l : 1 ≤ log X) :
    ∑ q ∈ Icc 1 N, ((q.divisors.card:ℝ)^d)^2 * (endpointError X q:ℝ) ≤
      3*(X:ℝ)*log X*(2*log X)^(2^(d*2+1) : ℕ) := by
  have lp := zero_lt_one.trans_le l
  calc
    _ ≤ ∑ q ∈ Icc 1 N, 3*(X:ℝ)*log X*((q.divisors.card:ℝ)^(d*2+1)/q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨low,high⟩ := mem_Icc.mp hq
      apply le_trans (mul_le_mul_of_nonneg_left (endpoint_trivial low (high.trans nx) l)
        (by positivity : 0 ≤ ((q.divisors.card:ℝ)^d)^2))
      rw [pow_succ _ (d*2),pow_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right nx)
        (by intros;positivity)).trans ?_
      exact (Scheme16Div.harmonic (d*2+1) X xp).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem interpolate (I : Finset ℕ) (w v : ℕ → ℝ) (nn : ∀ q, 0 ≤ v q) :
    (∑ q ∈ I, w q*v q)^2 ≤ (∑ q ∈ I, (w q)^2*v q)*(∑ q ∈ I,v q) := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun q => w q * √(v q)) (fun q => √(v q))
  have r : ∑ q ∈ I, √(v q)^2 = ∑ q ∈ I, v q :=
    sum_congr rfl (fun q _ => Real.sq_sqrt (nn q))
  have r₁ : ∑ q ∈ I, w q * √(v q) * √(v q) = ∑ q ∈ I, w q*v q := by
    apply sum_congr rfl
    intro q _
    rw [mul_assoc,Real.mul_self_sqrt (nn q)]
  have r₂ : ∑ q ∈ I, (w q * √(v q))^2 = ∑ q ∈ I, (w q)^2*v q := by
    apply sum_congr rfl
    intro q _
    rw [mul_pow,Real.sq_sqrt (nn q)]
  rwa [r,r₁,r₂] at h

theorem rate {x C : ℝ} (a b : ℕ) (c : 0 < C) (l : 0 < log x) :
    3*x*log x*(2*log x)^b * (C*x*(log x)^(-((b+1+a*2:ℕ):ℝ))) =
      (√(3*2^b*C)*x/(log x)^a)^2 := by
  rw [Real.rpow_neg l.le,Real.rpow_natCast,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    pow_add,pow_succ _ b,pow_mul]
  field_simp

theorem weighted_mangoldt {θ : ℝ} (ht : θ < 1/2) (a d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(X:ℝ)^θ⌋₊, (q.divisors.card:ℝ)^d * (endpointError X q:ℝ) ≤
        C*X/(log X)^a := by
  let b : ℕ := 2^(d*2+1)
  obtain ⟨C,cp,bv⟩ := Erdos287GapTheory.endpoint_polynomial θ ((b+1+a*2:ℕ):ℝ) ht
    (by positivity)
  refine ⟨√(3*2^b*C),by positivity,?_⟩
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 1,(tendsto_log_atTop.comp t).eventually_ge_atTop 1,
      t.eventually bv] with X xp l h
  change 1 ≤ log X at l
  have lp := zero_lt_one.trans_le l
  have lb : 1 ≤ (X:ℝ) := by exact_mod_cast xp
  have nx : ⌊(X:ℝ)^θ⌋₊ ≤ X := by
    have t := rpow_le_rpow_of_exponent_le lb (by linarith : θ ≤ 1)
    rw [Real.rpow_one] at t
    exact Nat.floor_le_of_le t
  have z := interpolate (Icc 1 ⌊(X:ℝ)^θ⌋₊) (fun q => (q.divisors.card:ℝ)^d)
    (fun q => (endpointError X q:ℝ)) (fun _ => NNReal.coe_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  refine z.trans ?_
  rw [← rate a b cp lp]
  exact mul_le_mul (moment d nx xp l) h (sum_nonneg (fun _ _ => NNReal.coe_nonneg _))
    (by positivity)

end
end Erdos287.Scheme16Small
