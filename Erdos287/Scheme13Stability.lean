import Erdos287.Scheme13LabelBound

/-! Stability under removing one prime survives summation over a marked slot. -/
namespace Erdos287.Scheme13Stability
open Finset Erdos287GapTheory.AffineSieve LocalModel Ordinary PrimeConditioned
open Scheme12Deletion Scheme12Projection Scheme13LabelBound
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ} {y : (ι → ℕ) → ℝ}

theorem remove_label (a : Labels ι T P) (p : PrimeIndex T P) (i : ι) :
    decode (Function.update a p none) i ∣ decode a i := by
  apply prod_dvd_prod_of_subset _ _ id
  intro q hq
  let t : PrimeIndex T P := ⟨q,assigned_good _ i hq⟩
  have h := (mem_assigned _ t i).mp hq
  apply (mem_assigned _ t i).mpr
  by_cases e : t = p
  · simp [e] at h
  · simpa only [Function.update_of_ne e] using h

theorem ordinary (hy : Decreasing y T P) :
    Stable (support T P) (owner (ι:=ι) (T:=T) (P:=P)) y := by
  intro u hu p
  let x := Function.update (owner (T:=T) (P:=P) u) p none
  have dv (i : ι) : decode x i ∣ u i := (remove_label (owner (T:=T) (P:=P) u) p i).trans (by
    rw [restore hu i])
  have h := supported_divisor hu dv
  exact ⟨_,h,decode_injective (restore_tuple h),hy.2 u hu _ h dv⟩

variable (m : ι)

theorem projected_div {u v : ι → ℕ} (hu : u ∈ projected m T P)
    (hm : v m = 1) (dv : ∀ i, v i ∣ u i) : v ∈ projected m T P := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  have h : v ∈ support T P := supported_divisor hr fun i => by
    by_cases a : i=m
    · simp [a,hm]
    simpa only [eraseSlot,Function.update_of_ne a] using dv i
  exact mem_image.mpr ⟨v,h,by simp [eraseSlot,← hm]⟩

theorem folded_mono (hy : Decreasing y T P) {u v : ι → ℕ}
    (hm : v m = 1)
    (dv : ∀ i, v i ∣ u i) : folded m y T P u ≤ folded m y T P v := by
  let f := fun r : ι → ℕ => Function.update v m (r m)
  have div (r : ι → ℕ) (hr : r ∈ fiber m u T P) (i : ι) : f r i ∣ r i := by
    by_cases a : i=m
    · simp [a,f]
    have e := congrFun (mem_filter.mp hr).2 i
    simp only [eraseSlot,Function.update_of_ne a] at e
    simpa only [f,Function.update_of_ne a,← e] using dv i
  have mem (r : ι → ℕ) (hr : r ∈ fiber m u T P) : f r ∈ fiber m v T P :=
    mem_filter.mpr ⟨supported_divisor (mem_filter.mp hr).1 (div r hr),
      by simp [eraseSlot,f,← hm]⟩
  have inj : Set.InjOn f (fiber m u T P) := by
    intro a ha b hb h
    funext i
    by_cases e : i=m
    · simpa [e,f] using congrFun h m
    simpa only [eraseSlot,Function.update_of_ne e] using congrFun
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) i
  unfold folded
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr mem)
    (fun _ hr _ => div_nonneg (hy.1 _ (mem_filter.mp hr).1) (Nat.cast_nonneg _)))
  rw [sum_image inj]
  refine sum_le_sum fun r hr => ?_
  have e : f r m = r m := Function.update_self ..
  rw [e]
  exact div_le_div_of_nonneg_right (hy.2 r (mem_filter.mp hr).1 _
    (mem_filter.mp (mem r hr)).1 (div r hr)) (Nat.cast_nonneg _)

theorem folded_stable (hy : Decreasing y T P) :
    Stable (projected m T P) (encode (T:=T) (P:=P) m) (folded m y T P) := by
  intro u hu p
  let x := Function.update (encode (T:=T) (P:=P) m u) p none
  let v := recover m x
  have hm : v m = 1 := by simp [v,recover]
  have dv (i : ι) : v i ∣ u i := by
    by_cases e : i=m
    · simp [e,hm]
    have z := remove_label (encode (T:=T) (P:=P) m u) p (⟨i,e⟩ : Remaining m)
    rw [decode_encode m hu] at z
    simpa only [v,recover,dif_neg e,x] using z
  have h := projected_div m hu hm dv
  refine ⟨v,h,decode_injective ?_,folded_mono m hy hm dv⟩
  funext i
  rw [decode_encode m h]
  simp only [v,recover,dif_neg i.property]
  rfl

end
end Erdos287.Scheme13Stability
