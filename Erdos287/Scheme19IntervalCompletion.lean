import Erdos287.Scheme19IntervalMode

namespace Erdos287.Scheme19Completion
open Finset Real Scheme18Triple
noncomputable section
set_option maxHeartbeats 1200000
variable {q : ℕ} [NeZero q]

theorem val_harmonic :
    ∑ r ∈ (univ : Finset (ZMod q)).erase 0, (r.val:ℝ)⁻¹ ≤ 1 + log q := by
  let S := (univ : Finset (ZMod q)).erase 0
  have sub : S.image ZMod.val ⊆ Icc 1 q := by
    intro n hn
    obtain ⟨r,h,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨ZMod.val_pos.mpr (mem_erase.mp h).1,r.val_lt.le⟩
  have h := harmonic_le_one_add_log q
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  apply le_trans _ h
  rw [←sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) (ZMod.val_injective q).injOn]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem interval_l1 (L : ZMod q) (H : ℕ) :
    ∑ r ∈ univ.erase (0:ZMod q), ‖intervalMode L H r‖ ≤ q*(1+log q) := by
  let S := univ.erase (0:ZMod q)
  have e : ∑ r ∈ S, ((-r).val:ℝ)⁻¹ = ∑ r ∈ S, (r.val:ℝ)⁻¹ := by
    refine sum_bij (fun r _ => -r)
      (fun _ h => mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp h).1,mem_univ _⟩)
      (fun _ _ _ _ h => neg_injective h) ?_ (fun _ _ => rfl)
    exact fun r hr => ⟨-r,mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hr).1,
      mem_univ _⟩,neg_neg _⟩
  calc
    _ ≤ ∑ r ∈ S, (q:ℝ)/2*((r.val:ℝ)⁻¹+((-r).val:ℝ)⁻¹) := by
      apply sum_le_sum
      intro r h
      apply (le_min_iff.mp (interval_mode_bound L H (mem_erase.mp h).1)).2.trans
      rw [←div_div, div_eq_mul_inv _ (freq r:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold freq
      rcases le_total r.val (-r).val with h|h
      · rw [min_eq_left h];exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h];exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,e]
      have h := mul_le_mul_of_nonneg_left (val_harmonic (q:=q)) (Nat.cast_nonneg (α:=ℝ) q)
      unfold S
      linarith

def segment (f : ZMod q → ℂ) (L : ZMod q) (H : ℕ) := ∑ j ∈ range H, f (L+(j:ZMod q))

theorem segment_identity (f : ZMod q → ℂ) (L : ZMod q) (H : ℕ) :
    (q:ℂ)*segment f L H - (H:ℂ)*∑ x, f x =
      ∑ r ∈ univ.erase (0:ZMod q), hat f r * intervalMode L H r := by
  rw [sum_erase_eq_sub (mem_univ _)]
  congr 1
  · simp_rw [segment,intervalMode,mul_sum]
    rw [sum_comm]
    simp_rw [invert_hat]
  · simp [hat,intervalMode,mul_comm]

theorem segment_bound (f : ZMod q → ℂ) (L : ZMod q) (H : ℕ) {B : ℝ} (bp : 0 ≤ B)
    (modes : ∀ r : ZMod q, r ≠ 0 → ‖hat f r‖ ≤ B) :
    ‖segment f L H - (H:ℂ)/q*(∑ x, f x)‖ ≤ B*(1+log q) := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have nz : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply le_of_mul_le_mul_left _ hp
  rw [←Complex.norm_natCast,←norm_mul,mul_sub,←mul_assoc,mul_div_cancel₀ _ nz,
    segment_identity,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r ∈ univ.erase (0:ZMod q), B*‖intervalMode L H r‖ := by
      apply sum_le_sum
      intro r h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (modes r (mem_erase.mp h).1) (norm_nonneg _)
    _ ≤ _ := by rw [←mul_sum,mul_left_comm (q:ℝ)];exact mul_le_mul_of_nonneg_left (interval_l1 L H) bp

end
end Erdos287.Scheme19Completion
