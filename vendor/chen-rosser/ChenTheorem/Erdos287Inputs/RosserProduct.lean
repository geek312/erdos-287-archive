import ChenTheorem.Erdos287Inputs.RosserMertens

/-! The dimension-one Euler-product estimate on every interval of primes. -/

open Finset Filter Erdos287RosserMertens
open scoped Classical
namespace Erdos287RosserProduct
noncomputable section

def euler (A B : ℕ) : ℝ := ∏ p ∈ (Ioc A B).filter Nat.Prime, (1-1/((p:ℝ)-1))
def w (p : ℕ) : ℝ := 1/((p:ℝ)-1)-1/(p:ℝ)

lemma factor_error {p : ℕ} (hp : 3≤p) :
    0≤ -Real.log (1-1/((p:ℝ)-1))-1/((p:ℝ)-1) ∧
    -Real.log (1-1/((p:ℝ)-1))-1/((p:ℝ)-1) ≤ 3*w p := by
  let x := (p:ℝ)
  have h : (3:ℝ)≤x := by dsimp [x]; exact_mod_cast hp
  have h1 : 0<x-1 := by linarith
  have h2 : 0<x-2 := by linarith
  have frac : 0 < 1-1/(x-1) := sub_pos.mpr ((div_lt_one h1).mpr (by linarith))
  have low := Real.log_le_sub_one_of_pos frac
  have up := Real.one_sub_inv_le_log_of_pos frac
  have eq : (1-1/(x-1))⁻¹-1-1/(x-1) = 1/((x-1)*(x-2)) := by
    have r : 1-1/(x-1)=(x-2)/(x-1) := by field_simp; ring
    rw [r,inv_div]
    field_simp [h1.ne',h2.ne']
    <;> ring
  have de : w p=1/(x*(x-1)) := by
    change 1/(x-1)-1/x=_
    field_simp
    <;> ring
  have compare : 1/((x-1)*(x-2)) ≤ 3*(1/(x*(x-1))) := by
    rw [mul_one_div]
    apply (div_le_div_iff₀ (mul_pos h1 h2) (mul_pos (by linarith) h1)).mpr
    nlinarith [mul_nonneg (show 0≤x-3 by linarith) h1.le]
  change 0≤ -Real.log (1-1/(x-1))-1/(x-1) ∧ -Real.log (1-1/(x-1))-1/(x-1) ≤ 3*w p
  rw [de]
  constructor <;> linarith

lemma weight_sum {A B : ℕ} (ha : 2≤A) (hab : A≤B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime,w p) ≤ 1/(A:ℝ) := by
  have non (p : ℕ) (hp : p∈Ioc A B) : 0≤w p := by
    have h : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := (mem_Ioc.mp hp).1; omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (Ioc A B)) (fun i hi _ => non i hi)).trans
  have tel := telescope (fun p : ℕ => -(1/(p:ℝ))) hab
  have eq : (∑ p ∈ Ioc A B,w p) = ∑ p ∈ Ioc A B,(-(1/(p:ℝ))- -(1/((p-1:ℕ):ℝ))) := by
    apply sum_congr rfl
    intro p hp
    have := (mem_Ioc.mp hp).1
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    dsimp [w]
    ring
  rw [eq,tel]
  linarith [show (0:ℝ)≤1/(B:ℝ) by positivity]

theorem dimension_one : ∃ C : ℝ, 0<C ∧ ∀ A B : ℕ, 2≤A → A≤B →
    |(-Real.log (euler A B))-Real.log (Real.log B/Real.log A)| ≤ C/Real.log A+4/A := by
  obtain ⟨C,hC,h⟩ := mertens_interval
  refine ⟨C,hC,fun A B ha hab => ?_⟩
  let P := (Ioc A B).filter Nat.Prime
  have p3 (p : ℕ) (hp : p∈P) : 3≤p := by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
  have eq : -Real.log (euler A B)-density A B =
      ∑ p ∈ P,(-Real.log (1-1/((p:ℝ)-1))-1/((p:ℝ)-1)) := by
    unfold euler density
    rw [Real.log_prod (fun p hp => by
      have hh : (3:ℝ)≤p := by exact_mod_cast p3 p hp
      exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))).ne'),←sum_neg_distrib,sum_sub_distrib]
  have low : 0 ≤ -Real.log (euler A B)-density A B := eq ▸ sum_nonneg (fun p hp => (factor_error (p3 p hp)).1)
  have up : -Real.log (euler A B)-density A B ≤ 3*(1/(A:ℝ)) := by
    rw [eq]
    apply (sum_le_sum (fun p hp => (factor_error (p3 p hp)).2)).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (weight_sum ha hab) (by norm_num)
  obtain ⟨u,v⟩ := abs_le.mp (h A B ha hab)
  apply abs_le.mpr
  rw [show (4:ℝ)/A=4*(1/A) by ring]
  constructor <;> linarith only [low,up,u,v,show (0:ℝ)≤1/A by positivity]

end
end Erdos287RosserProduct
#print axioms Erdos287RosserProduct.dimension_one
