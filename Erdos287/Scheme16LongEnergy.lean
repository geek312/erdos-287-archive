import Erdos287.Scheme15Lichtman
namespace Erdos287.Scheme16Long
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

variable {α : Type}

theorem partition (U : Finset α) (coarse : α → ℕ × ℕ) (B : ℝ)
    (h : ((U.image coarse).card:ℝ) ≤ B) :
    (U.card : ℝ)^2 ≤ B * ∑ x ∈ U, ((U.filter fun y => coarse y = coarse x).card : ℝ) := by
  let f := fun c => ((U.filter fun x => coarse x = c).card : ℝ)
  have sub : ∀ i ∈ U, coarse i ∈ U.image coarse := fun i hi => mem_image_of_mem _ hi
  have e : ∑ c ∈ U.image coarse, f c = (U.card:ℝ) := by
    simpa [f] using sum_fiberwise_of_maps_to sub (fun _ => (1:ℝ))
  have g : ∑ c ∈ U.image coarse, f c ^ 2 = ∑ x ∈ U, f (coarse x) := by
    rw [← sum_fiberwise_of_maps_to' sub f]
    apply sum_congr rfl
    intro c _
    rw [sum_const,nsmul_eq_mul,sq]
  rw [← e]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [g]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Cauchy's inequality on the coarse labels in each spectral cell.
The remaining energy counts ordered pairs with both labels fixed. -/
theorem weighted_energy (P : Packet) (S : Finset α) (key : α → ℕ × ℕ × ℕ)
    (coarse : α → ℕ × ℕ) (A : ℝ) (B : ℕ × ℕ × ℕ → ℝ) (hB : ∀ k, 0 ≤ B k)
    (dom : ∀ w ∈ Icc 1 ⌊P.W⌋₊, ∀ u ∈ window P.U, ∀ v ∈ window P.V,
      ‖P.b w u v‖ ≤ A * ((S.filter (fun x => key x = (w,u,v))).card : ℝ))
    (labels : ∀ k : ℕ × ℕ × ℕ,
      (((S.filter (fun x => key x = k)).image coarse).card : ℝ) ≤ B k) :
    normSq P ≤ A^2 * ∑ x ∈ S, B (key x) *
      ((S.filter (fun y => key y = key x ∧ coarse y = coarse x)).card : ℝ) := by
  let K := Icc 1 ⌊P.W⌋₊ ×ˢ (window P.U ×ˢ window P.V)
  let f := fun x => ((S.filter (fun y => key y = key x ∧ coarse y = coarse x)).card : ℝ)
  have e : normSq P = ∑ k ∈ K, ‖P.b k.1 k.2.1 k.2.2‖^2 := by
    simp only [normSq,K,sum_product]
  rw [e]
  calc
    _ ≤ ∑ k ∈ K, A^2*B k * ∑ x ∈ S with key x = k, f x := by
      apply sum_le_sum
      rintro ⟨w,u,v⟩ hk
      obtain ⟨hw,hu,hv⟩ := show w ∈ Icc 1 ⌊P.W⌋₊ ∧ u ∈ window P.U ∧ v ∈ window P.V by
        simpa only [K,mem_product] using hk
      refine (pow_le_pow_left₀ (norm_nonneg _) (dom _ hw _ hu _ hv) 2).trans ?_
      rw [mul_pow,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (partition _ coarse _ (labels (w,u,v))).trans (mul_le_mul_of_nonneg_left ?_ (hB _))
      apply sum_le_sum
      intro x hx
      simp only [filter_filter,f,(mem_filter.mp hx).2,le_refl]
    _ ≤ _ := by
      simp only [mul_assoc]
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact mul_nonneg (hB _) (Nat.cast_nonneg _)

end
end Erdos287.Scheme16Long
