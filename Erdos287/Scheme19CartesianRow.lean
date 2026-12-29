import Erdos287.Scheme19BoundaryMoment
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

def rowFn (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (n : ℕ) :=
  ∑ v ∈ terms B P X V β α t (n-1), g v.1 * f v.2

theorem rowFn_identity (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (i : ℕ) :
    rowFn B P X V g β f α t (i+1) * hb X (i+1) = entry B P X V g β f α t i := by
  rw [rowFn,Nat.add_sub_cancel,sum_mul,entry]

theorem rowFn_bound (fix : 2 ≤ B none * P) (good : GoodRoots B none (some none) P X α V g)
    (main : MainWeight (level β X) f) (i : ℕ) (t : ℝ) :
    |rowFn B P X V g β f α t (i+1)| ≤ ((productAt B i).divisors.card:ℝ)^4 := by
  let T := terms B P X V β α t i
  let D := (productAt B i).divisors
  have nz := (product_pos fix i).ne'
  have left (v : (ℕ × ℕ) × ℕ) (h : v ∈ T) : v.1 ∈ V :=
    (mem_product.mp (mem_filter.mp h).1).1
  have right (v : (ℕ × ℕ) × ℕ) (h : v ∈ T) : v.1.1 ∣ productAt B i :=
    root_support good fix (left v h) (mem_filter.mp h).2.2.2.2.2.1
  have bound : T.card ≤ D.card*D.card := by
    rw [←card_product]
    apply card_le_card_of_injOn (fun v => (v.1.1,v.2))
    · intro v h
      have dv := (mem_filter.mp h).2.2.2.2.2.2
      rw [shifted_dvd (by omega),Nat.add_sub_cancel] at dv
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨right v h,nz⟩,
        Nat.mem_divisors.mpr ⟨dv.trans (dvd_prod_of_mem (fun a => B a*i+B none)
          (mem_univ (some none))),nz⟩⟩
    · rintro ⟨⟨q,a⟩,r⟩ h ⟨⟨q',b⟩,r'⟩ h' eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have ma := (mem_filter.mp h).2.2.2.2.2.1
      have mb := (mem_filter.mp h').2.2.2.2.2.1
      have ab := (ma.symm.trans mb).eq_of_lt_of_lt (good _ (left _ h)).1.2.2.1
        (good _ (left _ h')).1.2.2.1
      exact congrArg (fun x => ((_,x),_)) ab
  rw [rowFn,Nat.add_sub_cancel]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ ∈ T, (D.card:ℝ)^2)
  · apply sum_le_sum
    intro v h
    have hr := mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2
    have a := Scheme16Root.weight_one main v.2 hr.1 ((Nat.cast_le.mpr hr.2).trans
      (Nat.floor_le (by unfold level;positivity)))
    have b : |g v.1| ≤ (D.card:ℝ)^2 := (good _ (left v h)).2.2.trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd nz (right v h)))) 2)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) a).trans b
  rw [sum_const,nsmul_eq_mul]
  have b : (T.card:ℝ) ≤ (D.card:ℝ)*D.card := by exact_mod_cast bound
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans_eq (by unfold D;ring)

end
end Erdos287.Scheme19Rect