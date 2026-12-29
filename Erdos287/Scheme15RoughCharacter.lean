import Erdos287.Scheme15RoughDefs

/-! Character orthogonality and exact product factorization for a fixed
reduced short class. -/
namespace Erdos287.Scheme15Rough
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {X r F h k : ℕ} [NeZero F] [NeZero h]

def twisted (X r : ℕ) (t : Fin 3) (χ : DirichletCharacter ℂ h)
    (ψ : DirichletCharacter ℂ F) (n : ℕ) : ℂ :=
  atom X r t n * χ (n : ZMod h) * ψ (n : ZMod F)

def interval (X r : ℕ) (f : Factor) (χ : DirichletCharacter ℂ h)
    (ψ : DirichletCharacter ℂ F) : ℂ :=
  ∑ n ∈ Icc f.lo f.hi, twisted X r f.tag χ ψ n

def moment (X r : ℕ) (f : Fin k → Factor) (a : (ZMod F)ˣ)
    (χ : DirichletCharacter ℂ h) : ℂ :=
  ∑ u : (ZMod h)ˣ, classes X r f a u * χ (u : ZMod h)

private theorem unit_class (χ : DirichletCharacter ℂ h) (u : ZMod h) (w : ℂ) :
    (∑ a : (ZMod h)ˣ, (if (a:ZMod h) = u then w else 0) * χ a) = w * χ u := by
  by_cases hp : IsUnit u
  · obtain ⟨a,rfl⟩ := hp
    simp [ite_mul,Units.val_inj]
  · have e (a : (ZMod h)ˣ) : (a:ZMod h) ≠ u := fun eq => hp (eq ▸ a.isUnit)
    simp [e,χ.map_nonunit hp]

omit [NeZero F] in
theorem open_moment (X r : ℕ) (f : Fin k → Factor) (a : (ZMod F)ˣ)
    (χ : DirichletCharacter ℂ h) :
    moment X r f a χ = ∑ z ∈ terms f,
      (if (a:ZMod F) = (value z:ZMod F) then weight X r f z else 0) *
        χ (value z:ZMod h) := by
  unfold moment classes
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : (a:ZMod F) = (value z:ZMod F)
  · simp only [e,true_and,if_true]
    exact unit_class χ _ _
  · simp [e]

omit [NeZero F] [NeZero h] in
theorem factor_twist (X r : ℕ) (f : Fin k → Factor) (χ : DirichletCharacter ℂ h)
    (ψ : DirichletCharacter ℂ F) :
    (∏ i, interval X r (f i) χ ψ) =
      ∑ z ∈ terms f, weight X r f z * χ (value z : ZMod h) * ψ (value z : ZMod F) := by
  unfold interval terms
  rw [prod_univ_sum (fun i => Icc (f i).lo (f i).hi)
    (fun i m => twisted X r (f i).tag χ ψ m)]
  refine sum_congr rfl fun z _ => ?_
  simp only [twisted,weight,value,prod_mul_distrib,Nat.cast_prod,map_prod]

theorem fixed_class (X r : ℕ) (f : Fin k → Factor) (a : (ZMod F)ˣ)
    (χ : DirichletCharacter ℂ h) :
    F.totient * moment X r f a χ =
       ∑ ψ : DirichletCharacter ℂ F, ψ ((a : ZMod F)⁻¹) * ∏ i, interval X r (f i) χ ψ := by
  rw [open_moment,mul_sum]
  simp_rw [factor_twist,mul_sum]
  rw [sum_comm (s:=univ) (t:=terms f)]
  refine sum_congr rfl fun z _ => ?_
  have he (ψ : DirichletCharacter ℂ F) :
      ψ ((a:ZMod F)⁻¹) * (weight X r f z * χ (value z : ZMod h) * ψ (value z : ZMod F)) =
      (ψ ((a:ZMod F)⁻¹) * ψ (value z : ZMod F)) * (weight X r f z * χ (value z : ZMod h)) := by ring
  simp_rw [he]
  rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit]
  split <;> simp

theorem fixed_class_le (X r : ℕ) (f : Fin k → Factor) (a : (ZMod F)ˣ)
    (χ : DirichletCharacter ℂ h) {B : ℝ}
    (bound : ∀ ψ : DirichletCharacter ℂ F, ‖∏ i, interval X r (f i) χ ψ‖ ≤ B) :
    ‖moment X r f a χ‖ ≤ B := by
  have fp : 0 < (F.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos F))
  apply le_of_mul_le_mul_left _ fp
  rw [← Complex.norm_natCast F.totient,← norm_mul,fixed_class,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq ?_)
  · intro ψ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans (bound ψ)
  · have k := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ F
    rw [Nat.card_eq_fintype_card] at k
    rw [sum_const,nsmul_eq_mul,card_univ,k]

end
end Erdos287.Scheme15Rough
