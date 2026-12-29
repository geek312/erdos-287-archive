import Erdos287.Scheme16RootLabel
import Erdos287.Scheme16RootUnit

namespace Erdos287.Scheme16Root
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1600000
open Scheme13RootReindex Scheme13LabelResidue Scheme13RationalShift Scheme13Mertens
open Scheme12AuxModel (Sites)
open Scheme11Grouped Scheme15Spectral
open scoped Classical

theorem sum_by_modulus {k : ℕ} {B : Sites (Fin k) → ℕ} {P X : ℕ}
    {V : Finset (ℕ × ℕ)} {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}
    (sys : System B P) (fixed : 2 ≤ B none * P)
    (good : GoodRoots B none (some none) P X α V g) (main : MainWeight (level β X) f)
    {E : ℕ → ℝ} (nn : ∀ m, 0 ≤ E m) {N : ℕ}
    (ub : ∀ w ∈ V, ∀ r ∈ Icc 1 ⌊level β X⌋₊, (r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t) →
      |expanded B none (some none) P X w r| ≤
        if B none*P*(w.1*r) ≤ N then E (B none*P*(w.1*r)) else 0) :
    |splitBlock B none (some none) P X V g β f true α t| ≤
      ∑ m ∈ Icc 1 N, (m.divisors.card:ℝ)^(k+5) * E m := by
  let F := B none * P
  let I := Icc 1 ⌊level β X⌋₊
  let U := V ×ˢ I
  let T := U.filter (fun x => total F x ≤ N)
  let c (x : Index) := (x.1.1.divisors.card:ℝ)^2 * E (total F x)
  have fp : 0 < F := by unfold F;omega
  have roots (x : Index) (h : x ∈ U) := (good x.1 (mem_product.mp h).1).1
  have mem : ∀ x ∈ T, total F x ∈ Icc 1 N := by
    intro x hx
    obtain ⟨u,b⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨Nat.mul_pos fp (Nat.mul_pos (Nat.pos_of_ne_zero (roots x u).1.ne_zero)
      (mem_Icc.mp (mem_product.mp u).2).1),b⟩
  refine le_trans (b:=∑ x ∈ T, c x) ?_ ?_
  · unfold T U
    rw [sum_filter,sum_product]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    change |g w| * |if _ then _ else (0:ℝ)| ≤
      if F * (w.1*r) ≤ N then (w.1.divisors.card:ℝ)^2 * E (F * (w.1*r)) else 0
    split
    next h =>
      have er := ub w hw r hr (of_decide_eq_true h)
      have wr := weight_one main r (mem_Icc.mp hr).1
        ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le (by unfold level;positivity)))
      rw [abs_mul]
      refine (mul_le_mul (good w hw).2.2
        ((mul_le_of_le_one_left (abs_nonneg _) wr).trans er) (by positivity) (by positivity)).trans ?_
      simp [F,mul_ite]
    next =>
      rw [abs_zero,mul_zero]
      split
      · exact mul_nonneg (by positivity) (nn _)
      · exact le_rfl
  rw [← sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun m hm => ?_
  let S := T.filter fun x => total F x = m
  have mp := (mem_Icc.mp hm).1
  have eq : ∀ x ∈ S, total F x = m := fun _ h => (mem_filter.mp h).2
  have card := count sys fp mp S (fun x h => roots x (mem_filter.mp (mem_filter.mp h).1).1) eq
  have bound (x : Index) (h : x ∈ S) : c x ≤ (m.divisors.card:ℝ)^2 * E m := by
    unfold c
    rw [eq x h]
    refine mul_le_mul_of_nonneg_right ?_ (nn m)
    have dv : x.1.1 ∣ m :=
      (dvd_mul_right _ x.2).trans ((dvd_mul_left _ F).trans (dvd_of_eq (eq _ h)))
    have sub : x.1.1.divisors ⊆ m.divisors := fun a ha =>
      Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans dv,Nat.ne_of_gt mp⟩
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card sub) 2
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nn m)
  rw [show k+5 = (Fintype.card (Sites (Fin k))+1)+2 by simp [Sites],pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

end
end Erdos287.Scheme16Root
