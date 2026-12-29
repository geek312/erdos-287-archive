import Mathlib

/-! The zero-location statement, the short-sum hypothesis and the moment
hypothesis are kept distinct. Characters here include imprimitive ones. -/
namespace Erdos287.Scheme7
open Finset
noncomputable section

def DirichletGRH : Prop :=
  ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

variable {n : ℕ} [NeZero n]

/-- Coefficients have already been collected in the unit classes modulo n.
The second vector may incorporate complex conjugation. -/
def centeredVariance (f g : (ZMod n)ˣ → ℂ) : ℂ :=
  (∑ a, ∑ b, f a * g b * ((if (a : ZMod n) = (b : ZMod n) then
    (n.totient : ℂ) else 0) - 1)) / (n.totient : ℂ)

def ShortTwistBounds (f g : (ZMod n)ˣ → ℂ) (B : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 →
    ‖∑ a, f a * χ ((a : ZMod n)⁻¹)‖ ≤ B ∧ ‖∑ b, g b * χ (b : ZMod n)‖ ≤ B

/-- Orthogonality removes the principal character exactly. -/
theorem centeredVariance_le {f g : (ZMod n)ˣ → ℂ} {B : ℝ}
    (hb : ShortTwistBounds f g B) : ‖centeredVariance f g‖ ≤ B^2 := by
  classical
  let S : Finset (DirichletCharacter ℂ n) := univ.erase 1
  have orth (a b : (ZMod n)ˣ) :
      (if (a : ZMod n) = (b : ZMod n) then (n.totient : ℂ) else 0) - 1 =
        ∑ χ ∈ S, χ ((a : ZMod n)⁻¹) * χ (b : ZMod n) := by
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b : ZMod n),
      ← Finset.sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ n))]
    have hu : IsUnit ((a : ZMod n)⁻¹) := by
      rw [ZMod.inv_coe_unit]
      exact (a⁻¹).isUnit
    rw [MulChar.one_apply hu, MulChar.one_apply b.isUnit, one_mul, add_sub_cancel_right]
  let w (χ : DirichletCharacter ℂ n) :=
    (∑ a, f a * χ ((a : ZMod n)⁻¹)) * (∑ b, g b * χ (b : ZMod n))
  have eq : centeredVariance f g = (∑ χ ∈ S, w χ) / (n.totient : ℂ) := by
    unfold centeredVariance
    congr 1
    simp_rw [orth, mul_sum]
    rw [show (∑ χ ∈ S, w χ) =
      ∑ χ ∈ S, ∑ a, ∑ b, f a*g b*(χ ((a : ZMod n)⁻¹)*χ (b : ZMod n)) by
        apply sum_congr rfl
        intro χ _
        dsimp [w]
        simp_rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
  have cp : 0 < n.totient := Nat.totient_pos.mpr (NeZero.pos n)
  have cs : S.card ≤ n.totient := by
    have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
    rw [Nat.card_eq_fintype_card] at hc
    exact (card_le_univ S).trans hc.le
  rw [eq, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0:ℝ) < n.totient)]
  calc
    _ ≤ ∑ χ ∈ S, ‖w χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ S, B^2 := by
      apply sum_le_sum
      intro χ hχ
      obtain ⟨hl,hr⟩ := hb χ (mem_erase.mp hχ).1
      dsimp [w]
      rw [norm_mul, sq]
      exact mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast cs) (sq_nonneg B)

/-- T can be any positive saving factor, e.g. x^c. Both inputs are explicit. -/
theorem weighted_variance_le {ι : Type*} (s : Finset ι)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (f g : ∀ i, (ZMod (q i))ˣ → ℂ)
    (w : ι → ℝ) {T V B : ℝ} (ht : 0 < T) (hv : 0 ≤ V)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : (∑ i ∈ s, w i)*T^2 ≤ V)
    (twists : ∀ i ∈ s, ShortTwistBounds (f i) (g i) B)
    (size : B^2 ≤ V*T) :
    (∑ i ∈ s, w i * ‖centeredVariance (f i) (g i)‖) ≤ V^2/T := by
  apply (le_div_iff₀ ht).mpr
  have le : (∑ i ∈ s, w i * ‖centeredVariance (f i) (g i)‖) ≤
      ∑ i ∈ s, w i * (V*T) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      ((centeredVariance_le (twists i hi)).trans size) (hw i hi)
  refine (mul_le_mul_of_nonneg_right le ht.le).trans ?_
  rw [← sum_mul]
  calc
    _ = ((∑ i ∈ s, w i)*T^2)*V := by ring
    _ ≤ V^2 := by simpa [sq] using mul_le_mul_of_nonneg_right mass hv

end
end Erdos287.Scheme7
