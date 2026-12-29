import Erdos287PrimeTheory.Scheme19ActualLevel

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

def clipped (N m : ℕ) := if m ∈ rangeBV N then discrepancy N m else 0
def prices (N D r : ℕ) := ∑ e ∈ D.divisors, ∑ a ∈ Icc 1 N, clipped N (D*r*e*a)

theorem clip_pos (N m : ℕ) : 0 ≤ clipped N m := by
  unfold clipped; split
  · exact disc_pos _ _
  · exact le_rfl

theorem prices_pos (N D r : ℕ) : 0 ≤ prices N D r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => clip_pos _ _

theorem tau_pos {D : ℕ} (dp : 0 < D) : 1 ≤ tau D := one_tau dp

theorem tau_divides {D k : ℕ} (kp : 0 < k) (dv : D ∣ k) : tau D ≤ tau k :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd kp.ne' dv))

def four (N : ℕ) := ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N))
abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
def modulus (v : Quad) := v.1.1*v.1.2*v.2.1*v.2.2

theorem four_cost (N K : ℕ) :
    (∑ v ∈ four N, tau v.1.1^K*clipped N (modulus v)) ≤
      ∑ k ∈ rangeBV N, tau k^(K+4) * discrepancy N k := by
  let T := (four N).filter fun v => modulus v ∈ rangeBV N
  have h (v : Quad) (hv : v ∈ T) : modulus v ∈ rangeBV N := (mem_filter.mp hv).2
  have rearrange : (∑ v ∈ four N, tau v.1.1^K*clipped N (modulus v)) =
      ∑ v ∈ T, tau v.1.1^K*discrepancy N (modulus v) := by
    simp only [T,clipped,sum_filter,mul_ite,mul_zero]
  rw [rearrange,←sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro k hk
  have kp : 0 < k := (mem_Icc.mp hk).1
  let P := T.filter fun v => modulus v = k
  have divides (v : Quad) (hv : v ∈ P) :
      v.1.1 ∣ k ∧ v.1.2 ∣ k ∧ v.2.1 ∣ k ∧ v.2.2 ∣ k := by
    rw [←(mem_filter.mp hv).2]
    unfold modulus
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _⟩
  have card : P.card ≤ k.divisors.card^4 := by
    have sub : P ⊆ ((k.divisors ×ˢ k.divisors) ×ˢ (k.divisors ×ˢ k.divisors)) := by
      intro v hv
      simpa only [mem_product,Nat.mem_divisors,kp.ne',ne_eq,not_false_eq_true,and_true,and_assoc]
        using divides v hv
    apply (card_le_card sub).trans_eq
    simp only [card_product]
    ring
  calc
    _ ≤ ∑ _v ∈ P, tau k^K*discrepancy N k := by
      apply sum_le_sum
      intro v hv
      rw [(mem_filter.mp hv).2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ tau v.1.1 by unfold tau; positivity)
        (tau_divides kp (divides v hv).1) K) (disc_pos _ _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pow_add,mul_comm (tau k^K) (tau k^4),mul_assoc]
      exact mul_le_mul_of_nonneg_right (show (P.card:ℝ) ≤ tau k ^ 4 by unfold tau; exact_mod_cast card)
        (mul_nonneg (show 0 ≤ tau k^K by unfold tau; positivity) (disc_pos N k))

theorem sum_prices (N K : ℕ) :
    (∑ D ∈ Icc 1 N, ∑ r ∈ Icc 1 N, tau D^K*prices N D r) ≤
      ∑ k ∈ rangeBV N, tau k^(K+4) * discrepancy N k := by
  apply le_trans _ (four_cost N K)
  rw [four, sum_product]
  rw [sum_product]
  apply sum_le_sum
  intro D hd
  apply sum_le_sum
  intro r _
  rw [sum_product,prices,mul_sum]
  simp_rw [mul_sum]
  unfold modulus
  dsimp only
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    have h := (mem_Icc.mp hd)
    have dvd := (Nat.mem_divisors.mp he).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd h.1,(Nat.le_of_dvd h.1 dvd).trans h.2⟩
  · intro e _ _
    exact sum_nonneg fun a _ => mul_nonneg (by unfold tau; positivity) (clip_pos _ _)

end
end Erdos287PrimeTheory.Scheme19Actual
