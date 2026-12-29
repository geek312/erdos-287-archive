import Erdos287.Scheme13SignedRows
import Erdos287.Scheme13Correction

namespace Erdos287.Scheme13SignedPrincipal
open Finset Chen.LinearSieve Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned
open Scheme10Far Scheme11Grouped Scheme11Projection Scheme12AuxRows Scheme12LocalIdentity
open Scheme12Mixture Scheme12Conditioning Scheme12Centered Scheme12AuxModel Scheme12SignedModel
open Scheme13SignedRows Scheme13Thinning Scheme13Packets
open scoped Classical
open private mix mixed_density at_mix squ from Erdos287.Scheme12LocalIdentity
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P T X : ℕ} {R : RosserCut}

set_option maxHeartbeats 1300000 in
theorem joint_identity (r : Roots ι X P) (inj : ∀ p, Function.Injective (r p))
    {i j : ι} (ne : i ≠ j) (hT : T ≤ X) (hP : R.P = goodPrimes P X)
    (l : (ι → ℕ) → ℝ) (K : ℕ) :
    modelMean (sifted r i) (fun x => markedAmp r l i j T x ^ 2 *
      ∑ t ∈ Icc 1 ⌊R.D⌋₊, if auxAt r j t x then aggregate R K t else 0) =
      formSum l i j P T R K := by
  unfold modelMean markedAmp formSum pairRows rows
  simp_rw [squ,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun e he => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : raw R t = 0
  · have eq : aggregate R K t = 0 := by
      rw [recover,Scheme12ContractedRosser.coeff,show rosserCoefficient R.P R.z true R.D t = 0 from h,zero_mul]
    simp [eq]
  have hm (x : Sample X P) : DivAt r (mix d e j t) x ↔
      (DivAt r d x ∧ DivAt r e x) ∧ auxAt r j t x := by
    simpa using at_mix (d:=d) (e:=e) (j:=j) (r:=t) (u:=t) r x
  rw [← mixed_density r inj ne hT hd he (monomial_factors hP h)]
  unfold joint modelMean
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [hm]
  by_cases a : DivAt r d x <;> by_cases b : DivAt r e x <;>
    by_cases c : auxAt r j t x <;> simp [a,b,c]

omit [Fintype ι] [DecidableEq ι] in
theorem dropped_injective (r : Roots (Sites ι) X P) (inj : ∀ p, Function.Injective (r p)) :
    ∀ p, Function.Injective (dropRoot (dropRoot r) p) :=
  fun p _ _ he => Option.some.inj (Option.some.inj (inj p he))

set_option maxHeartbeats 1200000 in
theorem exact_model (A : Sites ι → ℕ) (r : Roots (Sites ι) X P)
    (law : RootLaw A r) (inj : ∀ p,Function.Injective (r p))
    (hT : T ≤ X) (hP : R.P = goodPrimes P X)
    (hp : ∀ p : PrimeIndex X P, Fintype.card ι + 2 < p.val)
    (y : (Sites ι → ℕ) → ℝ) :
    formSum (coefficients T P y) none (some none) P T R (Fintype.card ι + 2) =
      modelMean (oneSet (marks r inj)) (fun x =>
        Z (dropRoot (dropRoot r)) (eraseTwo X P (pad T P y)) x ^ 2 *
          rosserEval (unblocked (marks r inj) x) primeDensity R.z true R.D) := by
  rw [← joint_identity r inj (by simp : (none : Sites ι) ≠ some none) hT hP,
    comparison hP (marks r inj) (dropped_injective r inj) hp _
      (square_invariant (marks r inj) _)]
  simp_rw [padded_amp hT r y,marked_centered A r law]
  rfl

theorem main_identification (A : Sites ι → ℕ) (r : Roots (Sites ι) X P)
    (law : RootLaw A r) (inj : ∀ p,Function.Injective (r p))
    (hT : T ≤ X) (hP : R.P = goodPrimes P X)
    (hp : ∀ p : PrimeIndex X P, Fintype.card ι + 2 < p.val)
    (y : (Sites ι → ℕ) → ℝ) (L U : ℕ) :
    pairRows (coefficients T P y) none (some none) P T R (Fintype.card ι + 2)
        (principal (A none) P L U) =
      mainFactor (A none) P L U * modelMean (oneSet (marks r inj)) (fun x =>
        Z (dropRoot (dropRoot r)) (eraseTwo X P (pad T P y)) x ^ 2 *
          rosserEval (unblocked (marks r inj) x) primeDensity R.z true R.D) := by
  rw [principal_factor,exact_model A r law inj hT hP hp]

end
end Erdos287.Scheme13SignedPrincipal
