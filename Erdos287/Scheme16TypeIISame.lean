import Erdos287.Scheme16TypeIISum
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

open Scheme16Div
variable {V H T A r : ℕ} {S : Finset Entry}

/-- When n=m, the congruence t ∣ n−m supplies no saving.
The nonzero frequency fixes t(h−k), which restores a divisor bound. -/
theorem same_sum (ha : 0 < A) (hr : 0 < r) (vp : 0 < V) (hp : 0 < H) (tp : 0 < T)
    (th : T*H ≤ V) (rows : ∀ x ∈ S, Off V H T x) :
    ∑ x ∈ S with x.n = x.m, charge A r S x ≤
      4*(V:ℝ)^2*(H:ℝ)^2*(1+Real.log V)^38 := by
  let F := S.filter fun x => x.n = x.m
  let R := Icc 1 V ×ˢ (Icc 1 T ×ˢ (Icc 1 H ×ˢ Icc 1 H))
  let f := fun x : Entry => (x.n,x.t,x.h,x.k)
  let W := fun a : ℕ × ℕ × ℕ × ℕ =>
    tau a.1 ^ 2 * tau a.2.1 * tau (Nat.dist a.2.2.1 a.2.2.2) * H
  have sub : F.image f ⊆ R := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have h := rows x (mem_filter.mp hx).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.np,h.nv⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨h.tp,h.tt⟩,mem_product.mpr ⟨mem_Icc.mpr ⟨h.hp,h.hh⟩,
        mem_Icc.mpr ⟨h.kp,h.kh⟩⟩⟩⟩
  have inj : Set.InjOn f F := by
    intro x hx y hy he
    simp only [f,Prod.mk.injEq] at he
    exact Entry.ext he.1 ((mem_filter.mp hx).2.symm.trans (he.1.trans (mem_filter.mp hy).2))
      he.2.2.1 he.2.2.2 he.2.1
  calc
    _ ≤ ∑ a ∈ F.image f, W a := by
      rw [sum_image inj]
      apply sum_le_sum
      intro x hx
      obtain ⟨u,e⟩ := mem_filter.mp hx
      have f1 : tau (x.n*x.m) ≤ tau x.n ^ 2 := by
        rw [←e,sq]
        exact card_mul_real _ _
      refine (mul_le_mul f1 (same_count ha hr rows u e) (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq ?_
      unfold W f tau
      ring
    _ ≤ ∑ a ∈ R, W a :=
      sum_le_sum_of_subset_of_nonneg sub (by intros;unfold W tau;positivity)
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) (same_mass vp hp tp th)
      simp only [R,W,sum_product,←sum_mul,←mul_sum,mul_assoc]

end
end Erdos287.Scheme16TypeII
