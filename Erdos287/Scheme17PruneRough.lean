import Erdos287.Scheme17PruneTail

namespace Erdos287.Scheme17Prune
open Finset Real
noncomputable section

theorem subset_polynomial (s : Finset ℕ) (x : ℝ) :
    ∑ t ∈ s.powerset, x^t.card = (1+x)^s.card := by
  simpa using (prod_one_add (f:=fun _ => x) s).symm

/-- Truncate inclusion-exclusion at k prime factors, with a pointwise remainder. -/
theorem roughness_truncation (s : Finset ℕ) (k : ℕ) :
    |(if s = ∅ then (1:ℝ) else 0) -
      ∑ t ∈ s.powerset with t.card ≤ k, (-1:ℝ)^t.card| ≤ 3^s.card/2^k := by
  have total : (if s = ∅ then (1:ℝ) else 0) =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card := by
    rw [subset_polynomial]
    split
    next h => simp [h]
    next h => simp [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  rw [total,← sum_filter_add_sum_filter_not s.powerset (fun t => t.card ≤ k)
    (fun t => (-1:ℝ)^t.card),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [le_div_iff₀ (by positivity),sum_mul,show (3:ℝ)=1+2 by norm_num,←subset_polynomial]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t : Finset ℕ => ¬ t.card ≤ k) s.powerset) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro t ht
  have lt := not_le.mp (mem_filter.mp ht).2
  simpa [abs_pow] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lt.le)

theorem retained_divisor {L : ℝ} (l : 1 ≤ L) {s : Finset ℕ}
    (cut : ∀ p ∈ s, (p:ℝ) ≤ exp (L^(1/4:ℝ)))
    (len : s.card ≤ ⌊L^(1/3:ℝ)⌋₊) :
    ((∏ p ∈ s, p):ℝ) ≤ exp (L^(7/12:ℝ)) := by
  have lp : 0 < L := by linarith
  apply le_trans (prod_le_prod (fun _ _ => Nat.cast_nonneg _) cut)
  rw [prod_const,←Real.exp_nat_mul,show (7/12:ℝ)=1/3+1/4 by norm_num,
    Real.rpow_add lp]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr len).trans (Nat.floor_le (by positivity))) (by positivity))

theorem repeated_short_entry (A : Finset ℕ) :
    ((A ×ˢ A).filter fun x => x.1 = x.2).card = A.card := by
  have id : ((A ×ˢ A).filter fun x => x.1 = x.2) = A.image (fun n => (n,n)) := by
    ext ⟨u,v⟩
    simp only [mem_filter,mem_product,mem_image,Prod.mk.injEq]
    grind
  rw [id,card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1)]

/-- Conditional on the first short entry, a shared rough prime imposes
one additional reduced progression in the second entry. -/
theorem common_prime {w J n : ℕ} (wp : 0 < w) (a d : ℤ)
    (rough : ∀ p ∈ n.primeFactors, w < p)
    (unit : ∀ p ∈ n.primeFactors, p.Coprime d.natAbs)
    (A : Finset ℕ) (hA : A ⊆ range J)
    (shared : ∀ i ∈ A, ∃ p ∈ n.primeFactors, p ∣ (a + d*(i:ℕ)).natAbs) :
    (A.card:ℝ) ≤ n.primeFactors.card * ((J:ℝ)/w + 1) := by
  have sub : A ⊆ n.primeFactors.biUnion (fun p => hits J p a d) := by
    intro i hi
    obtain ⟨p,h,g⟩ := shared i hi
    exact mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨hA hi,g⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  exact (hits_le (wp.trans (rough p hp)) (unit p hp)).trans
    (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Nat.cast_le.mpr (rough p hp).le)) _)

end
end Erdos287.Scheme17Prune
