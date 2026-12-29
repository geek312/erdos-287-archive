import Erdos287.Scheme17PruneSupport
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

variable {k : ℕ}
def interior (X j : ℕ) :=
  ((range X) \ cutSites X (roughCut X) (meshCut X j)).filter fun i =>
    ∀ p : ℕ, p.Prime → p ∣ i+1 → roughCut X < p

def mainTerm (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) : ℝ :=
  ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊,
    if ¬(r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t) ∧
       r.Coprime (B none * P) ∧ r.Coprime w.1 then
      g w * f r * (X / (((B none * P).totient:ℝ)*(w.1*r).totient)) else 0

theorem high_split (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) :
    splitBlock B none (some none) P X V g β f false α t =
      (∑ i ∈ range X, entry B P X V g β f α t i) - mainTerm B P X V g β f α t := by
  simp_rw [entry_expansion]
  rw [splitBlock,mainTerm,sum_comm,←sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum,sum_comm,←sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases low : (r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t)
  · simp only [low,active];simp
  by_cases c : r.Coprime (B none * P) ∧ r.Coprime w.1
  · simp only [low,decide_false,if_true,expanded,active,not_false_eq_true,true_and]
    rw [if_pos c,if_pos c]
    rw [show Ioc 0 X = Ico 1 (X+1) from by ext i;simp;omega, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,add_comm 1]
    rw [←mul_assoc (g w) (f r),mul_sub]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro ii _
    rw [mul_ite,mul_zero]
    split_ifs <;> tauto
  rcases not_and_or.mp c with h|h <;> simp [active,expanded,h]

theorem trimmed_interior (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) :
    trimmed B P X V g β f α t j =
      (∑ i ∈ interior X j, entry B P X V g β f α t i) - mainTerm B P X V g β f α t := by
  rw [trimmed,high_split,sub_right_comm,loss,←sum_sdiff_eq_sub (show cutSites X (roughCut X) (meshCut X j) ⊆ range X from filter_subset _ _)]
  congr 1
  rw [interior,sum_filter]
  apply sum_congr rfl
  intro i hi
  split
  · rfl
  next h =>
    have hn := mt (hb_rough (mem_range.mp (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2) h
    simp [entry,not_ne_iff.mp hn]

end
end Erdos287.Scheme18Witness

