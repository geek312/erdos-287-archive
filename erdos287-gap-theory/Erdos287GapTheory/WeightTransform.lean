import Erdos287GapTheory.DiagonalizeBV

namespace Erdos287GapTheory.AffineSieve
open Finset

/-- Möbius inversion at a squarefree coordinate gives one centered factor
for each prime that divides the value of the affine form. -/
theorem coordinate_transform {r T : ℕ} (m : ℕ) (hr : Squarefree r) (hT : r≤T) :
    (∑ d ∈ Icc 1 T, if d∣r ∧ d∣m then ((ArithmeticFunction.moebius d:ℤ):ℝ)*d else 0) =
    ∏ p ∈ (r.gcd m).primeFactors, (1-(p:ℝ)) := by
  classical
  have hg := hr.squarefree_of_dvd (Nat.gcd_dvd_left r m)
  have he : (Icc 1 T).filter (fun d => d∣r ∧ d∣m) = (r.gcd m).divisors := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2,hg.ne_zero⟩
    · exact fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hr.ne_zero),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hr.ne_zero) h.1.1).trans hT⟩, h.1⟩
  rw [← sum_filter,he]
  simpa only [ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply] using
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      (ArithmeticFunction.id : ArithmeticFunction ℝ)
      ArithmeticFunction.isMultiplicative_id.natCast hg).symm

/-- The actual finite sieve weight, with the project's coefficient transform,
expressed as a square in the original data on divisor tuples. -/
theorem weight_transform {ι : Type*} [Fintype ι] [DecidableEq ι] (T P : ℕ)
    (A : ι → ℕ) (y : (ι → ℕ) → ℝ) (n : ℕ) :
    weight A (support T P) (coefficients T P y) n =
      (∑ r ∈ support T P, (y r / ∏ i, ((r i).totient:ℝ)) *
        ∏ i, ∏ p ∈ ((r i).gcd (form A i n)).primeFactors, (1-(p:ℝ)))^2 := by
  classical
  let box := Fintype.piFinset fun _ : ι => Icc 1 T
  let h := fun (d : ι → ℕ) => ∀ i, d i ∣ form A i n
  let b := fun (d : ℕ) => ((ArithmeticFunction.moebius d:ℤ):ℝ)*d
  let c := fun r : ι → ℕ => y r / ∏ i, ((r i).totient:ℝ)
  have extend : (∑ d ∈ support T P, if h d then coefficients T P y d else 0) =
      ∑ d ∈ box, if h d then coefficients T P y d else 0 := by
    apply sum_subset (filter_subset _ _)
    intro d _ hd
    have hz : coefficients T P y d = 0 := by_contra fun hn => hd (coefficients_supported hn)
    simp [hz]
  unfold weight
  congr 1
  rw [extend]
  have expand (d : ι → ℕ) : (if h d then coefficients T P y d else 0) =
      ∑ r ∈ support T P, c r * ∏ i, (if d i∣r i ∧ d i∣form A i n then b (d i) else 0) := by
    unfold coefficients
    rw [sum_filter,mul_sum]
    by_cases hd : h d
    · rw [if_pos hd]
      apply sum_congr rfl; intro r _
      simp only [Fintype.prod_ite_zero]
      by_cases hdr : ∀ i, d i∣r i
      · rw [if_pos hdr,if_pos (fun i => ⟨hdr i,hd i⟩)]
        rw [Nat.cast_prod]
        change (∏ i, b (d i)) * c r = c r * (∏ i, b (d i))
        ring
      · rw [if_neg hdr,if_neg (fun hh => hdr (fun i => (hh i).1)),mul_zero,mul_zero]
    · rw [if_neg hd]
      symm; apply sum_eq_zero; intro r _
      rw [Fintype.prod_ite_zero,if_neg (fun hh => hd fun i => (hh i).2),mul_zero]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl; intro r hr
  rw [← mul_sum]
  dsimp only [box]
  rw [Finset.sum_prod_piFinset (Icc 1 T) (fun i d => if d∣r i ∧ d∣form A i n then b d else 0)]
  congr 1
  apply prod_congr rfl; intro i _
  have hsq := (mem_filter.mp hr).2.2.2.squarefree_of_dvd (dvd_prod_of_mem r (mem_univ i))
  exact coordinate_transform _ hsq (mem_Icc.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hr).1) i)).2

end Erdos287GapTheory.AffineSieve
