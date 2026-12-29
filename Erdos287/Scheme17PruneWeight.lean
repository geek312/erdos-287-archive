import Erdos287.Scheme17PruneRoots
import Erdos287.Scheme17PruneRough

namespace Erdos287.Scheme17Prune
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

def exponent (k : ℕ) := 2*⌈(2:ℝ)/1⌉₊*((univ : Finset (Sites (Fin k))).card*8)
def cost (B : Sites (Fin k) → ℕ) :=
  (2:ℝ)^(exponent k+1) * (∑ r, ((B r).divisors.card:ℝ)^(exponent k+1)) *
    5^(2^exponent k : ℕ)

theorem cost_nonneg (B : Sites (Fin k) → ℕ) : 0 ≤ cost B := by unfold cost;positivity

def cutSites (X w J : ℕ) : Finset ℕ :=
  (range X).filter fun i => i+1 ∈ smallPowers w X.log2 ∨ i+1 ≤ X/J ∨
      (X:ℝ) ≤ ((i+1:ℕ):ℝ)*(1+1/(J:ℝ))^8

theorem cut_card (X w J : ℕ) (pos : 1 ≤ J) :
    (cutSites X w J).card ≤ w * X.log2 + 256*(X/J)+257 := by
  let s := (Icc 1 X).filter fun n => n ≤ X/J ∨ (X:ℝ) ≤ (n:ℝ)*(1+1/(J:ℝ))^8
  have u := boundary_strip J X pos s (fun n h => (mem_Icc.mp (mem_filter.mp h).1).2)
    (fun n h => (mem_filter.mp h).2)
  have v : (smallPowers w X.log2).card ≤ w*X.log2 := by
    apply card_image_le.trans
    rw [card_product]
    simpa using Nat.mul_le_mul_right (Icc 1 X.log2).card (card_filter_le (s:=Icc 1 w) Nat.Prime)
  have sub : (cutSites X w J).card ≤ (smallPowers w X.log2 ∪ s).card := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i h
      obtain ⟨hi,l⟩ := mem_filter.mp h
      exact mem_union.mpr (l.imp_right fun b => mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.succ_pos i,mem_range.mp hi⟩,b⟩)
    · exact (add_left_injective 1).injOn
  rw [add_assoc]
  exact sub.trans ((card_union_le _ _).trans (Nat.add_le_add v u))

theorem entry_moment (sys : System B P) (fix : 2 ≤ B none*P) (mx : ∀ r, B r ≤ X)
    (good : GoodRoots B none (some none) P X α V g)
    (main : MainWeight (level β X) f) (A : Finset ℕ) (hA : A ⊆ range X) (t : ℝ) :
    |∑ i ∈ A, entry B P X V g β f α t i|^2 ≤
      A.card * (log X)^2 * (cost B * X * (1+log X)^(2^exponent k : ℕ)) := by
  have xp := (sys.slope none).trans_le (mx none)
  have xx : 1 ≤ (X:ℝ) := by exact_mod_cast xp
  have conv (r : Sites (Fin k)) (i : ℕ) :
      (↑(B none) + (B r:ℤ)*i).natAbs = B r*i+B none := by
    rw [add_comm,←Nat.cast_mul,←Nat.cast_add,Int.natAbs_natCast]
  have m := product_moment 8 xx (by norm_num : (0:ℝ) ≤ 2) zero_lt_one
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
    (fun i => |entry B P X V g β f α t i|)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at b
  apply b.trans
  rw [mul_assoc (A.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (log X)^2 * ∑ i ∈ A, ((productAt B i).divisors.card:ℝ)^8 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      apply (pow_le_pow_left₀ (abs_nonneg _) (entry_bound fix good main
        (mem_range.mp (hA hi)) t) 2).trans
      rw [mul_pow,←pow_mul,mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply m.trans_eq
      change (2:ℝ)^(exponent k+1) * X * (∑ r, ((B r).divisors.card:ℝ)^(exponent k+1)) *
        ((3+2)*(1+log X))^(2^exponent k : ℕ) = _
      rw [mul_pow];unfold cost;ring


end
end Erdos287.Scheme17Prune

