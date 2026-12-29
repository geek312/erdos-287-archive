import Erdos287.Scheme18SquareAtoms
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}


variable {G : Group} {T : Finset Pair} {q u s m n n' : ℕ}

theorem paired_multiplicity (sys : System B P)
    (sub : T ⊆ tied B P X U V α t J b G)
    (loc : ∀ p ∈ T, outer (B (some none)) G p.1 = ((q,u),s,m) ∧
      short G p.1 = n ∧ short G p.2 = n') :
    let E := fiberBound (B none) (B (some none)) m
    T.card ≤ E n * E n' := by
  intro E
  have inc : T ⊆ T.image Prod.fst ×ˢ T.image Prod.snd :=
    fun _ hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  apply le_trans (card_le_card inc)
  rw [card_product]
  apply Nat.mul_le_mul
  · apply multiplicity (q:=q) (u:=u) (s:=s) (G:=G) (V:=V) (b:=b) (J:=J)
      (α:=α) (t:=t) (X:=X) (U:=U) sys
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact (mem_product.mp (mem_filter.mp (sub hp)).1).1
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact ⟨(loc p hp).1,(loc p hp).2.1⟩
  · apply multiplicity (q:=q) (u:=u) (s:=s) (G:=G) (V:=V) (b:=b) (J:=J)
      (α:=α) (t:=t) (X:=X) (U:=U) sys
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact (mem_product.mp (mem_filter.mp (sub hp)).1).2
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact ⟨(mem_filter.mp (sub hp)).2.symm.trans (loc p hp).1,(loc p hp).2.2⟩

theorem bounded_energy (sys : System B P)
    (sub : T ⊆ tied B P X U V α t J b G)
    (loc : ∀ p ∈ T, outer (B (some none)) G p.1 = ((q,u),s,m))
    (F : Pair → ℝ) {A : ℝ} (ap : 0 ≤ A) (bound : ∀ p ∈ T, |F p| ≤ A) :
    let E := fiberBound (B none) (B (some none)) m
    let K := fun p : Pair => (short G p.1,short G p.2)
    energy T K F ≤ ∑ z ∈ T.image K, ((E z.1 * E z.2:ℕ)*A)^2 := by
  intro E K
  apply sum_le_sum
  intro y _
  let W := T.filter fun p => K p = y
  have inc : W ⊆ T := filter_subset _ _
  have size : W.card ≤ E y.1 * E y.2 := by
    apply paired_multiplicity sys (Subset.trans inc sub) (q:=q) (u:=u) (s:=s)
    intro p hp
    exact ⟨loc p (inc hp),Prod.mk.inj (mem_filter.mp hp).2⟩
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun p hp => bound p (inc hp)))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) ap

end
end Erdos287.Scheme18Witness

