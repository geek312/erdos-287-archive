import Erdos287.Scheme17HBPartition

namespace Erdos287.Scheme17HB
open Finset
noncomputable section

def region1 (t r a : ℝ) : Prop :=
  8*t < 1+7*a ∧ 3*t < 4*a ∧ 10*t < 3+6*a ∧ 14*t < 3+10*a ∧
    13*t < 3+9*a-r ∧ 9*t < 3+5*a-r ∧ 4*t < 1+3*a-r

def regions (t r a b c : ℝ) : Prop :=
  let P := a+b
  let v := 1-P-c
  region1 t r a ∨
    (P+c/4 > 3*t/2 ∧ P > t+r/2) ∨
    (v ≤ c ∧ 5*t < 2-2*v+2*c) ∨
    (2*P+c > 5*t-1 ∧ 6*P-c > 14*t-3 ∧ 4*P-2*c > 8*t+r-2)

def passes (x : Box) (t r : ℝ) : Prop :=
  (∃ i : Index, i.val < 4 ∧ t < x i) ∨
  (∃ i j : Index, i.val < 4 ∧ j.val < 4 ∧ i ≠ j ∧ 0 < x i ∧ 0 < x j ∧ 3*t < 2*(x i+x j)) ∨
  (∃ i : Index, i.val < 4 ∧ 1/2 < x i ∧ region1 t r (x i)) ∨
  ∃ i j k : Index, i.val < 4 ∧ j.val < 4 ∧ k.val < 4 ∧
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x k > 0 ∧ x k ≤ x j ∧ x j ≤ x i ∧
    regions t r (x i) (x j) (x k)

/-- The partition needs only the two elementary obstructions from the full union. -/
theorem failed_box_partition (x : Box) (nn : ∀ i, 0 ≤ x i) (one : mass x univ = 1)
    (trunc : ∀ i : Index, 4 ≤ i.val → x i ≤ 13/50)
    {t r : ℝ} (tl : 13/25 ≤ t) (tu : t ≤ 3/5)
    (fail : ¬ passes x t r) : Triple x ((1-3*t/2)/6) := by
  have cap : ∀ i, x i ≤ t := by
    intro i
    by_cases h : i.val < 4
    · exact le_of_not_gt (fun g => fail (Or.inl ⟨i,h,g⟩))
    linarith [trunc i (le_of_not_gt h)]
  apply three_blocks x nn one (fun i => by linarith [cap i]) _ (by linarith)
  intro i j ne
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · by_contra! h
      exact fail (Or.inr (Or.inl ⟨i,j,hi,hj,ne,by linarith [cap j],
        by linarith [cap i],by linarith⟩))
    linarith [trunc j (le_of_not_gt hj),cap i]
  linarith [trunc i (le_of_not_gt hi),cap j]

theorem semi_smooth_three_block (x : Box) (nn : ∀ i, 0 ≤ x i)
    (one : mass x univ = 1) (trunc : ∀ i : Index, 4 ≤ i.val → x i ≤ 13/50) :
    (¬ passes x (7/13) (10/27) → Triple x (5/156)) ∧
    (¬ passes x (78/145) (10/27) → Triple x (14/435)) := by
  constructor <;> intro h <;>
    convert failed_box_partition x nn one trunc (by norm_num) (by norm_num) h using 1 <;> norm_num

end
end Erdos287.Scheme17HB
