import Erdos287GapTheory.DiagonalTransfer
import Erdos287GapTheory.PrimeMomentBound

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset PrimeConditioned
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairedBox (m : ι) (P : ℕ) (R : ℝ) :=
  (atomBox (Option ι) P R).filter fun b =>
    (b ∘ some)∈support ⌊R⌋₊ P ∧ (b ∘ secondSlot m)∈support ⌊R⌋₊ P

private def pack (m : ι) (v : (ι→ℕ)×(ι→ℕ)) : Option ι→ℕ
  | none => v.2 m
  | some i => v.1 i

private theorem pack_right (m : ι) (r s : ι→ℕ) (h : eraseSlot m r=eraseSlot m s) :
    pack m (r,s) ∘ secondSlot m = s := by
  funext i
  by_cases hi : i=m
  · simp [hi,secondSlot,pack]
  · simpa [eraseSlot,Function.update_of_ne hi,Function.comp_def,secondSlot,pack,hi] using congrFun h i

private theorem erase_agree (m : ι) (b : Option ι→ℕ) :
    eraseSlot m (b ∘ some) = eraseSlot m (b ∘ secondSlot m) := by
  funext i
  by_cases hi : i=m <;> simp [hi,eraseSlot,secondSlot,Function.update_of_ne,Function.comp_def]

private theorem total_weight (m : ι) (u r s : ι→ℕ) (hr : eraseSlot m r=u) :
    ((r m).totient:ℝ)⁻¹ * ((s m).totient:ℝ)⁻¹ *
      (∏ i : Remaining m,((u i).totient:ℝ)⁻¹) =
      ∏ j : Option ι,(((pack m (r,s) j).totient:ℝ)⁻¹) := by
  rw [Fintype.prod_option,← mul_prod_erase univ (fun i => (((pack m (r,s) (some i)).totient:ℝ)⁻¹)) (mem_univ m)]
  have eq : (∏ i : Remaining m,((u i).totient:ℝ)⁻¹) =
      ∏ i∈univ.erase m,((r i).totient:ℝ)⁻¹ := by
    rw [Finset.prod_subtype (univ.erase m) (fun i => by simp : ∀ i : ι,i∈univ.erase m ↔ i≠m)]
    apply prod_congr rfl; intro i _
    rw [← hr]; simp [eraseSlot,Function.update_of_ne i.property]
  rw [eq]; dsimp [pack]; ring

/-- Expand the square in each fiber. A valid box point remembers the common
coordinates and the two free entries. Each divisor tuple retains its own
product cutoff and coprimality requirements. -/
theorem folded_box (m : ι) (P : ℕ) (R : ℝ) (y : (ι→ℕ)→ℝ) :
    projectedDiagonal m y ⌊R⌋₊ P =
      ∑ b∈pairedBox m P R, y (b ∘ some)*y (b ∘ secondSlot m)*
        (∏ j,((b j).totient:ℝ)⁻¹) := by
  let T := ⌊R⌋₊
  let U := projected m T P
  let S := pairedBox m P R
  let key := fun b : Option ι→ℕ => eraseSlot m (b ∘ some)
  let g := fun b : Option ι→ℕ => y (b ∘ some)*y (b ∘ secondSlot m)*(∏ j,((b j).totient:ℝ)⁻¹)
  have maps (b) (hb : b∈S) : key b∈U := mem_image_of_mem (eraseSlot m) (mem_filter.mp hb).2.1
  change (∑ u∈U,(folded m y T P u)^2*_) = ∑ b∈S,g b
  rw [← sum_fiberwise_of_maps_to maps g]
  apply sum_congr rfl; intro u _
  let A := fiber m u T P
  change (∑ r∈A,y r/((r m).totient:ℝ))^2*_ = _
  rw [pow_two,sum_mul_sum,← sum_product (f:=fun v : (ι→ℕ)×(ι→ℕ) => (y v.1/((v.1 m).totient:ℝ))*(y v.2/((v.2 m).totient:ℝ))),Finset.sum_mul]
  apply sum_bij (fun v _ => pack m v)
  · rintro ⟨r,s⟩ hv
    obtain ⟨hr,hs⟩ := mem_product.mp hv
    obtain ⟨hr₀,hru⟩ := mem_filter.mp hr
    obtain ⟨hs₀,hsu⟩ := mem_filter.mp hs
    have h := pack_right m r s (hru.trans hsu.symm)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hr₀,by rwa [h]⟩,hru⟩
    apply Fintype.mem_piFinset.mpr
    intro i; cases i with
    | none => exact Fintype.mem_piFinset.mp (support_box.mp hs₀).1 m
    | some j => exact Fintype.mem_piFinset.mp (support_box.mp hr₀).1 j
  · rintro ⟨r,s⟩ h₁ ⟨t,v⟩ h₂ he
    obtain ⟨hr,hs⟩ := mem_product.mp h₁
    obtain ⟨ht,hv⟩ := mem_product.mp h₂
    apply Prod.ext
    · exact funext fun i => congrFun he (some i)
    · have h := congrArg (fun b : Option ι→ℕ => b ∘ secondSlot m) he
      rwa [pack_right m r s ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm),
        pack_right m t v ((mem_filter.mp ht).2.trans (mem_filter.mp hv).2.symm)] at h
  · intro b hb
    obtain ⟨hS,hkey⟩ := mem_filter.mp hb
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hS
    refine ⟨(b ∘ some,b ∘ secondSlot m),mem_product.mpr ⟨mem_filter.mpr ⟨hl,hkey⟩,
      mem_filter.mpr ⟨hr,(erase_agree m b).symm.trans hkey⟩⟩,?_⟩
    funext i; cases i <;> simp [pack,secondSlot]
  · rintro ⟨r,s⟩ hv
    obtain ⟨hr,hs⟩ := mem_product.mp hv
    have h := pack_right m r s ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm)
    dsimp only [g,Prod.fst,Prod.snd]
    rw [h,← total_weight m u r s (mem_filter.mp hr).2]
    change y r/_*(y s/_)*_ = y r*y s*_
    ring

theorem normalized_folded_box (m : ι) (P : ℕ) (R : ℝ) :
    projectedDiagonal m (fun r => testF (logPoint R r)) ⌊R⌋₊ P /
      (sieveMass P R)^(Fintype.card (Option ι)) =
      ∑ b∈pairedBox m P R, marginalProduct m (logPoint R b) * ∏ j,atomProb P R (b j) := by
  rw [folded_box,Finset.sum_div]
  apply sum_congr rfl; intro b _
  unfold atomProb
  rw [prod_div_distrib,prod_const,card_univ,mul_div_assoc]
  rfl

/-- The folded diagonal with its actual normalization and both free slots,
compared to the unrestricted product probability on the enlarged box. -/
theorem folded_removal {k W d : ℕ} (m : Fin k) (hW : W≠0) (hd : 0<d)
    {R : ℝ} (hR : 1<R) {B : ℝ} (hB : 0≤B)
    (bounded : ∀ b∈atomBox (Option (Fin k)) (preMod W (d+1)) R, |marginalProduct m (logPoint R b)|≤B) :
    let P := preMod W (d+1)
    let box := atomBox (Option (Fin k)) P R
    |(∑ b∈box,marginalProduct m (logPoint R b)*∏ i,atomProb P R (b i)) -
        projectedDiagonal m (fun r => testF (logPoint R r)) ⌊R⌋₊ P/(sieveMass P R)^(k+1)| ≤
        B*((k+1:ℝ)^2/d) := by
  intro P box
  letI : LinearOrder (Option (Fin k)) := inferInstanceAs (LinearOrder (WithBot (Fin k)))
  have ec : Fintype.card (Option (Fin k))=k+1 := by simp
  rw [←ec,normalized_folded_box]
  have H := marginal_support_removal (ι:=Fin k) some (secondSlot m) (Option.some_injective _)
    (secondSlot_injective m) hW hd hR hB bounded
  have cnt (J : Finset (Option (Fin k)×Option (Fin k))) : (J.card:ℝ)≤(k+1:ℝ)^2 := by
    have h := J.card_le_univ
    simpa [pow_two] using (show (J.card:ℝ)≤(Fintype.card (Option (Fin k)×Option (Fin k)):ℝ) by exact_mod_cast h)
  have H' := H.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (cnt _) (Nat.cast_nonneg d)) hB)
  simpa only [pairedBox,box,P,marginalProduct,Finset.sum_filter] using H'

end
end Erdos287GapTheory.AffineSieve.Transfer
