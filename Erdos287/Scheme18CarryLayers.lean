import Erdos287.Scheme18CarryLocal
import Erdos287.Scheme17HyperShared

namespace Erdos287.Scheme18Global
open Finset Scheme14 Scheme17Hyper Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {A : Finset ℕ} {M p q : ℕ}

def off (A : Finset ℕ) (p : ℕ) := A.filter (fun n => ¬ p ∣ n)
def firstLayer (A : Finset ℕ) (p : ℕ) := off (cofactorSet A p) p
def secondLayer (A : Finset ℕ) (p : ℕ) := cofactorSet A (p^2)

theorem cofactor_scaling (p : ℕ) (A : Finset ℕ) :
    mass (cofactorSet A p) / p + mass (off A p) = mass A := by
  have s : mass (cofactorSet A p) / p = mass (A.filter (p ∣ ·)) := by
    unfold mass cofactorSet
    rw [sum_image,sum_div]
    · apply sum_congr rfl
      intro n h
      rw [div_eq_mul_inv,← mul_inv,←Nat.cast_mul,Nat.div_mul_cancel (mem_filter.mp h).2]
    intro i hi j hj eq
    simpa only [Nat.div_mul_cancel (mem_filter.mp hi).2, Nat.div_mul_cancel (mem_filter.mp hj).2]
      using congrArg (· * p) eq
  rw [s]
  exact sum_filter_add_sum_filter_not _ _ _

theorem secondLayer_eq (hp : 0 < p) (A : Finset ℕ) :
    secondLayer A p = cofactorSet (cofactorSet A p) p := by
  ext k
  rw [secondLayer,mem_cofactorSet (pow_pos hp _),mem_cofactorSet hp,mem_cofactorSet hp,
    sq,mul_assoc]

theorem layer_units (hp : 0 < p) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p^3) : ∀ k ∈ secondLayer A p, ¬ p ∣ k := by
  intro k h d
  obtain ⟨pos,u⟩ := inside _ ((mem_cofactorSet (pow_pos hp 2)).mp h)
  have dv : p^3 ∣ k*p^2 := by rw [pow_succ'];exact Nat.mul_dvd_mul d (dvd_refl _)
  exact small.not_ge ((Nat.le_of_dvd pos dv).trans u)

theorem carry_identity (hp : p.Prime) (one : mass A = 1) :
    mass (secondLayer A p) / p + mass (firstLayer A p) =
      (p:ℚ) * (1-mass (off A p)) := by
  rw [secondLayer_eq hp.pos,firstLayer,cofactor_scaling p]
  have e := cofactor_scaling p A
  rw [one] at e
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne_zero)).mp
    (eq_sub_of_add_eq e) |>.trans (mul_comm _ _)

/-- Congruence modulo the square expressed as divisibility in the localization. -/
theorem local_square_carry (hp : p.Prime) (one : mass A = 1) :
    Regular p ((mass (secondLayer A p) + p * mass (firstLayer A p))/(p:ℚ)^2) ∧
    Regular p (mass (secondLayer A p) / p) := by
  have u : Regular p 1 := by simpa using regular_nat hp 1
  have v := Regular.sub hp u
    (normalized_mass hp (A:=off A p) (fun _ h => (mem_filter.mp h).2)).1
  have t := (normalized_mass hp (A:=firstLayer A p) (fun _ h => (mem_filter.mp h).2)).1
  have r := carry_identity hp one
  constructor
  · have pos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    rw [show (mass (secondLayer A p) + p * mass (firstLayer A p))/(p:ℚ)^2 =
      1-mass (off A p) by field_simp at r ⊢;linarith]
    exact v
  · rw [eq_sub_of_add_eq r]
    exact Regular.sub hp (Regular.mul hp (regular_nat hp _) v) t

/-- Reduction of the top layer and the shifted target for the exact valuation-one layer. -/
theorem two_layer_carry (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (small : M < p^3) (one : mass A = 1) :
    (∑ k ∈ secondLayer A p, (k:ZMod p)⁻¹) = 0 ∧
    Regular p (mass (secondLayer A p) / p) ∧
    (∑ j ∈ firstLayer A p, (j:ZMod p)⁻¹) = -residue p (mass (secondLayer A p) / p) := by
  have r := (local_square_carry hp one).2
  refine ⟨?_,r,?_⟩
  · rw [← (normalized_mass hp (layer_units hp.pos inside small)).2]
    convert residue_p_mul hp r using 2
    rw [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]
  · have u : Regular p 1 := by simpa using regular_nat hp 1
    have v := Regular.sub hp u
      (normalized_mass hp (A:=off A p) (fun _ h => (mem_filter.mp h).2)).1
    obtain ⟨l,e⟩ := normalized_mass hp (A:=firstLayer A p) (fun _ h => (mem_filter.mp h).2)
    rw [← e,eq_neg_iff_add_eq_zero,add_comm,←residue_add hp r l,carry_identity hp one]
    exact residue_p_mul hp v

theorem second_layer_shared (hp : 0 < p) (hq : 0 < q) (A : Finset ℕ) :
    Shared (p^2) q (secondLayer A p) (cofactorSet A q) :=
  shared_of_global (fun k => by rw [secondLayer,mem_cofactorSet (pow_pos hp _),mul_comm])
    (fun k => by rw [mem_cofactorSet hq,mul_comm])

/-- A cofactor in the top layer is strictly smaller than p. -/
theorem no_high_overlap (hp : p ≤ M.sqrt) (small : M < p^3) (hq : M.sqrt < q) :
    M < p^2*q :=
  small.trans_le (by rw [pow_succ];exact Nat.mul_le_mul_left _ (hp.trans hq.le))

end
end Erdos287.Scheme18Global

