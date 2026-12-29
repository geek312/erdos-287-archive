import Erdos287.Scheme19Boundary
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

def edgeExponent (k : ℕ) := 2*⌈(2:ℝ)/1⌉₊*((univ : Finset (Sites (Fin k))).card*24)
def edgeCost (B : Sites (Fin k) → ℕ) :=
  (2:ℝ)^(edgeExponent k+1) * (∑ r, ((B r).divisors.card:ℝ)^(edgeExponent k+1)) *
    5^(2^edgeExponent k : ℕ)

theorem edgeCost_nonneg (B : Sites (Fin k) → ℕ) : 0 ≤ edgeCost B := by unfold edgeCost;positivity


theorem edge_moment (sys : System B P) (mx : ∀ r, B r ≤ X)
    (A : Finset ℕ) (hA : A ⊆ range X) (F : ℕ → ℝ)
    (bd : ∀ i ∈ A, |F i| ≤ 16*((productAt B i).divisors.card:ℝ)^12 * log X) :
    |∑ i ∈ A, F i|^2 ≤
      A.card * (log X)^2 * (256*edgeCost B * X * (1+log X)^(2^edgeExponent k : ℕ)) := by
  have xp := (sys.slope none).trans_le (mx none)
  have xx : 1 ≤ (X:ℝ) := by exact_mod_cast xp
  have conv (r : Sites (Fin k)) (i : ℕ) :
      (↑(B none) + (B r:ℤ)*i).natAbs = B r*i+B none := by
    rw [add_comm,←Nat.cast_mul,←Nat.cast_add,Int.natAbs_natCast]
  have m := product_moment 24 xx (by norm_num : (0:ℝ) ≤ 2) zero_lt_one
    (by rw [Real.rpow_one]) (J:=X) univ univ_nonempty (fun _ => (B none:ℤ)) (fun r => (B r:ℤ))
    (fun r _ => by exact_mod_cast (sys.slope r).ne') (by
      intro r _ i hi
      rw [conv,Real.rpow_two,sq]
      have b := Nat.add_le_add (Nat.mul_le_mul_right i (mx r)) (mx none)
      rw [←Nat.mul_succ] at b
      exact_mod_cast b.trans (Nat.mul_le_mul_left X (mem_range.mp hi))) A hA
    (fun r _ i _ => by have := sys.slope none; positivity)
  dsimp only at m
  simp only [conv,Int.natAbs_natCast] at m
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2).trans ?_
  have b := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ))
    (fun i => |F i|)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at b
  apply b.trans
  rw [mul_assoc (A.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)

  calc
    _ ≤ (256*(log X)^2) * ∑ i ∈ A, ((productAt B i).divisors.card:ℝ)^24 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      apply (pow_le_pow_left₀ (abs_nonneg _) (bd i hi) 2).trans
      ring_nf
      exact le_rfl
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left m (by positivity))
      apply le_of_eq
      change 256*log X^2*((2:ℝ)^(edgeExponent k+1) * X *
        (∑ r, ((B r).divisors.card:ℝ)^(edgeExponent k+1)) *
        ((3+2)*(1+log X))^(2^edgeExponent k : ℕ)) = _
      rw [mul_pow];unfold edgeCost;ring

theorem edge_log_saving (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (a : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, 1 ≤ meshCut X j ∧
      ∀ F : ℕ → ℝ, (∀ i < X, i ∉ stripSites X j → F i = 0) →
        (∀ i < X, |F i| ≤ 16*((productAt B i).divisors.card:ℝ)^12 * log X) →
        |∑ i ∈ range X, F i| ≤ (X:ℝ)/(log X)^a := by
  have cn := edgeCost_nonneg B
  filter_upwards [budget a (2^edgeExponent k) (300*256*edgeCost B) (by positivity)] with j h
  filter_upwards [h,eventually_ge_atTop (B none*P)] with X u hx
  refine ⟨u.1,?_⟩
  intro F supp bd
  have l := log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ)<X)
  have sub : stripSites X j ⊆ range X := filter_subset _ _
  rw [←sum_subset sub (fun i hi h => supp i (mem_range.mp hi) h),le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow]
  apply le_trans _ u.2
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (edge_moment sys (fun r => (mx r).trans hx) _ sub F (fun i hi => bd i (mem_range.mp (sub hi)))).trans
  have c := Nat.cast_le (α:=ℝ) |>.mpr (strip_card u.1)
  rw [Nat.cast_mul,Nat.cast_ofNat] at c
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (sq_nonneg _))
    (by positivity))
  exact le_of_eq (by ring)

end
end Erdos287.Scheme19Rect