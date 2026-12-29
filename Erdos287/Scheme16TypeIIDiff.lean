import Erdos287.Scheme16DivDistance
import Erdos287.Scheme16TypeIIBlock
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

open Scheme16Div
variable {V H T A r : ℕ} {S : Finset Entry}

abbrev tau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
abbrev charge (A r : ℕ) (S : Finset Entry) (x : Entry) :=
  tau (x.n*x.m) * (block A r S x).card

/-- Sum over distinct short entries, keeping the divisibility t ∣ n−m. -/
theorem diff_sum (ha : 0 < A) (hr : 0 < r) (vp : 0 < V)
    (rows : ∀ x ∈ S, Off V H T x) (lower : ∀ x ∈ S, H ≤ 2*x.n) :
    ∑ x ∈ S with x.n ≠ x.m, charge A r S x ≤
      12 * (V:ℝ)^2 * (H:ℝ)^2 * (1+Real.log V)^32 := by
  let F := S.filter fun x => x.n ≠ x.m
  let R := Icc 1 V ×ˢ (Icc 1 V ×ˢ (Icc 1 H ×ˢ Icc 1 H))
  let d := fun b : ℕ × ℕ × ℕ × ℕ => (Nat.dist b.1 b.2.1).divisors
  let f : Entry → (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) :=
    fun x => ⟨(x.n,x.m,x.h,x.k),x.t⟩
  let w := fun n m : ℕ => tau n * tau m * (3 * (Nat.gcd n m : ℝ) * tau (Nat.dist n m))
  let W := fun a : (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) => w a.1.1 a.1.2.1
  have sub : F.image f ⊆ R.sigma d := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨k,n⟩ := mem_filter.mp hx
    have h := rows x k
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h.np,h.nv⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨h.mp,h.mv⟩,mem_product.mpr ⟨mem_Icc.mpr ⟨h.hp,h.hh⟩,
        mem_Icc.mpr ⟨h.kp,h.kh⟩⟩⟩⟩,Nat.mem_divisors.mpr ⟨h.step,(Nat.dist_pos_of_ne n).ne'⟩⟩
  have inj : Set.InjOn f F := by
    intro x _ y _ he
    have z : (x.n,x.m,x.h,x.k) = (y.n,y.m,y.h,y.k) := congrArg Sigma.fst he
    simp only [Prod.mk.injEq] at z
    exact Entry.ext z.1 z.2.1 z.2.2.1 z.2.2.2
      (congrArg (fun a : (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) => a.2) he)
  calc
    _ ≤ ∑ a ∈ F.image f, W a := by
      rw [sum_image inj]
      apply sum_le_sum
      intro x hx
      obtain ⟨u,n⟩ := mem_filter.mp hx
      exact mul_le_mul (card_mul_real _ _) (diff_count ha hr rows u (lower _ u) n)
        (Nat.cast_nonneg _) (by positivity)
    _ ≤ ∑ a ∈ R.sigma d, W a :=
      sum_le_sum_of_subset_of_nonneg sub (by intros;unfold W w tau;positivity)
    _ = 3 * (H:ℝ)^2 * ∑ n ∈ Icc 1 V, ∑ m ∈ Icc 1 V,
        tau n * tau m * tau (Nat.dist n m)^2 * (n.gcd m:ℝ) := by
      simp only [sum_sigma,R,d,W,sum_product,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,Nat.card_Icc,
        Nat.add_sub_cancel,mul_sum]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro m _
      unfold w tau
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (distance V vp)
      (by positivity : (0:ℝ) ≤ 3*(H:ℝ)^2)).trans_eq (by ring)

end
end Erdos287.Scheme16TypeII
