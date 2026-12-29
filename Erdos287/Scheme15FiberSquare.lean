import Erdos287.Scheme15FiberClasses
import Mathlib.Analysis.Complex.Basic

/-! Expanding the Type II square after all labels have been restored. -/
namespace Erdos287.Scheme15Repair
open Finset
open scoped ComplexConjugate

theorem label_product_sum {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (u v : ℂ) :
    (∑ z : α, (if a = z then u else 0) * conj (if b = z then v else 0)) =
      if a = b then u * conj v else 0 := by
  rw [sum_eq_single a]
  · by_cases h : a = b
    · simp [h]
    · simp [h,Ne.symm h]
  · intro z _ ne
    simp [Ne.symm ne]
  · simp

/-- The coefficient is fixed across the class labels. Thus opening
the enlarged sum of squares costs a pair of congruences, with no
additional factor equal to the number of classes. -/
theorem open_class_square (L q : ℕ) [NeZero L] [NeZero q]
    (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) :
    (↑(∑ z : ZMod L × ZMod q, ‖∑ x ∈ S, if label L q x = z then b x else 0‖^2) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, if (L:ℤ) ∣ x.1-y.1 ∧ (q:ℤ) ∣ x.2-y.2
        then b x * conj (b y) else 0 := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [label_product_sum,label_eq_iff]

theorem typeII_second_cauchy (t : ℤ) (l F q g : ℕ)
    (ht : t ≠ 0) (hl : 0 < l) (hF : 0 < F) (hq : 0 < q) (hg : 0 < g)
    (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℂ) :
    let L := t.natAbs*l*F*q*g
    letI : NeZero L := ⟨by unfold L; positivity⟩
    letI : NeZero q := ⟨hq.ne'⟩
    (↑(∑ z : ZMod L × ZMod q, ‖∑ x ∈ S, if label L q x = z then b x else 0‖^2) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, if (L:ℤ) ∣ x.1-y.1 ∧ (q:ℤ) ∣ x.2-y.2
        then b x * conj (b y) else 0 := by
  intro L
  let : NeZero L := ⟨by unfold L; positivity⟩
  let : NeZero q := ⟨hq.ne'⟩
  exact open_class_square L q S b

end Erdos287.Scheme15Repair
