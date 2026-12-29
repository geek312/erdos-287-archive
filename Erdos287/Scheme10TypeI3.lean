import Erdos287.Scheme9GRHElevenEffective
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# A complete three-variable Fourier kernel and its exponent budget

The centered product congruence has a complete coefficient of size at
least √(φ(D)(φ(D)−1)). This tests a uniform coefficient bound followed by
absolute summation. It does not limit cancellation after weighting.
-/

namespace Erdos287.Scheme10TypeI3

open Finset Scheme9Eleven
noncomputable section

/-- Finite orthogonality for a real array embedded in an additive group. -/
private theorem fourier_mass {T G : Type} [Fintype T] [AddCommGroup G] [Fintype G]
    (f : T → G) (hf : Function.Injective f) (w : T → ℝ) :
    ∑ χ : AddChar G ℂ, (∑ t, (w t : ℂ) * χ (f t)) *
      (∑ u, (w u : ℂ) * (-χ) (f u)) =
      ((Fintype.card G : ℝ) * ∑ t, w t ^ 2 : ℝ) := by
  classical
  push_cast
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  have h (χ : AddChar G ℂ) (u : T) :
      (w u : ℂ)*χ (f u) * ((w t : ℂ)*(-χ) (f t)) =
        ((w t : ℂ)*w u) * χ (f u - f t) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.neg_apply]
    ring
  simp only [h, ← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, hf.eq_iff, mul_ite,
    mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

/-- Vertices are units. The desired product is z. -/
def centered {D : ℕ} [NeZero D] (z : (ZMod D)ˣ)
    (t : (ZMod D)ˣ × (ZMod D)ˣ × (ZMod D)ˣ) : ℝ :=
  (if t.2.2 = (t.1*t.2.1)⁻¹*z then 1 else 0) - (D.totient : ℝ)⁻¹

def kernel {D : ℕ} [NeZero D] (z : (ZMod D)ˣ)
    (χ : AddChar (ZMod D × ZMod D × ZMod D) ℂ) : ℂ :=
  ∑ t, (centered z t : ℂ) * χ (t.1, t.2.1, t.2.2)

/-- For each pair of units exactly one third coordinate is prescribed. -/
theorem centered_energy {D : ℕ} [NeZero D] (z : (ZMod D)ˣ) :
    ∑ t, centered z t ^ 2 = (D.totient : ℝ) * (D.totient - 1 : ℝ) := by
  have hp : (0:ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos D)
  have row (a b : (ZMod D)ˣ) :
      ∑ c, centered z (a,b,c) ^ 2 = 1 - (D.totient : ℝ)⁻¹ := by
    simp only [centered, sub_sq, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, ite_mul, mul_zero, zero_mul, sum_add_distrib, sum_sub_distrib,
      sum_ite_eq', mem_univ, if_true, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    field_simp
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, row]
  simp only [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  field_simp

theorem kernel_mass {D : ℕ} [NeZero D] (z : (ZMod D)ˣ) :
    ∑ χ, kernel z χ * kernel z (-χ) =
      ((D : ℝ)^3 * ((D.totient : ℝ)*(D.totient - 1 : ℝ)) : ℝ) := by
  let f : (ZMod D)ˣ × (ZMod D)ˣ × (ZMod D)ˣ → ZMod D × ZMod D × ZMod D :=
    fun t => (t.1,t.2.1,t.2.2)
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    simpa [f, Prod.mk.injEq, Units.val_inj] using h
  rw [← centered_energy z]
  have h := fourier_mass f hf (centered z)
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul,
    show (D : ℝ)*(D*D) = D^3 by ring] at h
  exact h

/-- Thus a pointwise bound for every complete frequency costs essentially D.
The statement also applies to composite auxiliary times main moduli. -/
theorem kernel_uniform_lower {D : ℕ} [NeZero D] (z : (ZMod D)ˣ)
    {C : ℝ} (bound : ∀ χ, ‖kernel z χ‖ ≤ C) :
    (D.totient : ℝ)*(D.totient - 1 : ℝ) ≤ C^2 := by
  have hp : (0:ℝ) < D := by exact_mod_cast NeZero.pos D
  have h := norm_sum_le (univ : Finset (AddChar (ZMod D × ZMod D × ZMod D) ℂ))
    (fun χ => kernel z χ * kernel z (-χ))
  rw [kernel_mass, Complex.norm_real, Real.norm_eq_abs] at h
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  refine (le_abs_self _).trans (h.trans ?_)
  calc
    _ ≤ ∑ _χ : AddChar (ZMod D × ZMod D × ZMod D) ℂ, C^2 := by
      apply sum_le_sum
      intro χ _
      rw [norm_mul, sq]
      exact mul_le_mul (bound _) (bound _) (norm_nonneg _) ((norm_nonneg _).trans (bound χ))
    _ = _ := by
      simp only [sum_const, card_univ, AddChar.card_eq, Fintype.card_prod, ZMod.card,
        nsmul_eq_mul, Nat.cast_mul]
      ring

theorem prime_kernel_lower {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (z : (ZMod p)ˣ) {C : ℝ} (bound : ∀ χ, ‖kernel z χ‖ ≤ C) :
    (p:ℝ)-2 ≤ C := by
  have low := kernel_uniform_lower z bound
  have pos : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  have large : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one] at low
  by_contra! h
  nlinarith

/-- With triple mass W, summing x^(1−W) residual terms and x^(ξ+θ)
moduli at an effective cost x^(ξ+θ−η) per term gives this relative
exponent. A gain η may come from a joint estimate rather than a
uniform bound on individual frequencies. -/
def relative (ξ θ W η : ℝ) : ℝ := 2*(ξ+θ)-W-η

/-- Sharp loss on the critical box, including arbitrary auxiliary exponents. -/
theorem critical_obstruction {ξ θ : ℝ} (level : 6/11 ≤ ξ) (aux : 0 ≤ θ)
    (i j k : Fin 8) :
    2/11 ≤ relative ξ θ (criticalWeight i + criticalWeight j + criticalWeight k) 0 := by
  have bound (u : Fin 8) : criticalWeight u ≤ 10/33 := by
    unfold criticalWeight; split_ifs <;> norm_num
  unfold relative
  linarith [bound i,bound j,bound k]

/-- The three long factors are jointly optimal. There is a strict saving
uniformly over the closed rectangle exactly above the stated threshold. -/
theorem exact_gain {B A η : ℝ} (level : 6/11 ≤ B) (aux : 0 ≤ A) :
    (∀ ξ ∈ Set.Icc (6/11) B, ∀ θ ∈ Set.Icc 0 A,
      ∃ i j k : Fin 8, 4 ≤ i.val ∧ i.val < j.val ∧ j.val < k.val ∧
        relative ξ θ (criticalWeight i + criticalWeight j + criticalWeight k) η < 0) ↔
      2*(B+A)-10/11 < η := by
  constructor
  · intro h
    obtain ⟨i,j,k,_,_,_,ht⟩ := h B ⟨level,le_rfl⟩ A ⟨aux,le_rfl⟩
    have lo := critical_obstruction (ξ:=6/11) (θ:=0) le_rfl le_rfl i j k
    unfold relative at *
    linarith
  · intro h ξ hx θ ht
    refine ⟨4,5,6,by decide,by decide,by decide,?_⟩
    norm_num [relative,criticalWeight]
    linarith only [h,hx.2,ht.2]

/-- A joint estimate of effective cost D^(13/20), D=x^(ξ+θ), would
suffice in the Scheme 9 rectangle. Only the exponent implication is asserted. -/
theorem target_margin {ξ θ : ℝ} (main : ξ ≤ capacity) (aux : θ ≤ alpha) :
    relative ξ θ (10/11) ((7/20)*(ξ+θ)) ≤ -1888757/220000000 ∧
    ξ+θ-10/11 < -36/100 := by
  unfold relative
  unfold capacity at main
  unfold alpha at aux
  constructor <;> linarith

end
end Erdos287.Scheme10TypeI3
