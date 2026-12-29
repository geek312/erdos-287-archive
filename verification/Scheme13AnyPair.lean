import verification.Scheme13DimensionFloor

/-! All coordinate pairs of one smooth symmetric test have the same
continuous moment. This identifies the pair used in the lower bound
with the moment used in the sufficient construction. -/
namespace Erdos287.Scheme13AnyPair
open MeasureTheory Erdos287GapTheory.Maynard.Cube Scheme13Models
open Scheme13BoxInner Scheme12DoubleBox Scheme13CubeBridge
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000
variable {k n : ℕ} {δ : ℝ} {f : V n → ℝ}

set_option backward.isDefEq.respectTransparency.types false in
theorem permute (e : Equiv.Perm (Fin n)) (g : V n → ℝ) :
    (∫ x in box n δ, g x) = ∫ x in box n δ, g (x ∘ e) := by
  let σ : V n ≃ᵐ V n := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
  have h : MeasurePreserving σ :=
    volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have s : σ ⁻¹' box n δ = box n δ := by
    ext x
    change (x ∘ e) ∈ box n δ ↔ x ∈ box n δ
    constructor
    · intro v
      exact ⟨fun i => by simpa using v.1 (e.symm i),fun i => by simpa using v.2 (e.symm i)⟩
    · intro v
      exact ⟨fun i => v.1 (e i),fun i => v.2 (e i)⟩
  rw [← h.map_eq,setIntegral_map_equiv,s,h.map_eq]
  rfl

theorem move (hf : Test f δ) (e : Equiv.Perm (Fin n)) (i : Fin n) (x : V n) :
    op δ i f (x ∘ e) = op δ (e i) f x := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  change f (Function.update (x ∘ e) i t) = f (Function.update x (e i) t)
  rw [← Function.update_comp_eq_of_injective x e.injective i t,hf.symm]

theorem exchange (hf : Test f δ) {a b i j : Fin n} (ab : a ≠ b) (ij : i ≠ j) :
    dot δ (op δ a f) (op δ b f) = dot δ (op δ i f) (op δ j f) := by
  let h := Equiv.swap a i
  have ha : h a = i := Equiv.swap_apply_left _ _
  have hn : i ≠ h b := by rw [← ha]; exact h.injective.ne ab
  let e := h.trans (Equiv.swap (h b) j)
  have ea : e a = i := by
    simp only [e,Equiv.trans_apply,ha,Equiv.swap_apply_of_ne_of_ne hn ij]
  have eb : e b = j := Equiv.swap_apply_left _ _
  unfold dot
  rw [permute e (fun x => op δ a f x * op δ b f x)]
  simp only [move hf,ea,eb]

theorem any {f : V (k+2) → ℝ} (hu : δ ≤ 1) (hf : Test f δ)
    {i j : Fin (k+2)} (ij : i ≠ j) :
    mean (paired f) = dot δ (op δ i f) (op δ j f) := by
  exact (original_pair hu (test_thin hf) hf.smooth).trans (exchange hf (Fin.succ_ne_zero _) ij)

open Finset Scheme13GroupGram Scheme13RowGram

theorem joint {G m : ℕ} {f : V (k+2) → ℝ} (hu : δ ≤ 1) (hf : Test f δ)
    (z : (Fin G × Fin m) ≃ Fin (k+2)) :
    off δ f z ≤ (G:ℝ)*m^2*mean (paired f) := by
  have nn : 0 ≤ mean (paired f) := by
    rw [Scheme13ScaledTest.paired_mean hf.smooth]
    exact integral_nonneg fun _ => sq_nonneg _
  have h : off δ f z ≤ ∑ _g : Fin G, ∑ _i : Fin m, ∑ _j : Fin m, mean (paired f) := by
    refine sum_le_sum fun g _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs with e
    · exact nn
    · have n := z.injective.ne (show (g,i) ≠ (g,j) by simp [e])
      rw [one_mul,one_mul,any hu hf n]
  refine h.trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring


end
end Erdos287.Scheme13AnyPair
