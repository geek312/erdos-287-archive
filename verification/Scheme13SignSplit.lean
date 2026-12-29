import verification.Scheme13Comparator
import verification.Scheme13Trace

/-! Total coefficient bound for the exact, disjoint split of the
Rosser expansion. The parity of a long segment costs two alternatives. -/
namespace Erdos287.Scheme13SignSplit
open Finset Scheme13Separation Scheme13Comparator
open Scheme13RosserScore Scheme13CapPack Scheme13Trace
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {X Y : Type} [Fintype X] {n : ℕ} {P : Finset ℕ} {z : ℕ}
  {A R : X → ℝ} {B : Y → ℝ} {x : X → List ℕ} {y : Y → List ℕ}

theorem left_cut (hn : Fintype.card X < 2^n) (l : X → ℝ) (a : ∀ i, 0 < A i) (B : Y → ℝ) :
    Rect n (fun i j => l i < A i * B j) := by
  exact (below hn (fun i => l i / A i) B).iff fun i j => by
    rw [div_lt_iff₀ (a i),mul_comm]

theorem right_cut (hn : Fintype.card X < 2^n) (l : Y → ℝ) (A : X → ℝ) (b : ∀ j, 0 < B j) :
    Rect n (fun i j => l j < A i * B j) :=
  (above hn A (fun j => l j / B j)).iff fun _ j => div_lt_iff₀ (b j)

theorem last_cut (hn : Fintype.card X < 2^n) (b : ∀ j, 0 < B j)
    (c : ∀ i, 0 < ((x i).prod:ℝ)) (A : X → ℝ) (y : Y → List ℕ) (u : Bool) :
    Rect ((n:ℝ)+n) (fun i j =>
      ((x i).prod:ℝ) * score (turn u (x i)) (y j) < A i * B j) := by
  have v (t : Bool) : Rect n (fun i j => turn u (x i) = t ∧
      ((x i).prod:ℝ) * score t (y j) < A i * B j) := by
    apply Rect.localLeft
    apply (right_cut hn (fun j => score t (y j)) (fun i => A i/(x i).prod) b).iff
    intro i j
    rw [div_mul_eq_mul_div,lt_div_iff₀ (c i),mul_comm (score _ _)]
  apply ((v false).or (v true) (fun _ _ a c => Bool.false_ne_true (a.1.symm.trans c.1))).iff
  intro i j
  cases turn u (x i) <;> simp

theorem stops_cost (hn : Fintype.card X < 2^n) (c : ∀ i, 0 < ((x i).prod:ℝ))
    (R : X → ℝ) (y : Y → List ℕ) :
    Rect (1+(n:ℝ)) (fun i j => Stops (R i) (x i) (y j)) := by
  have b := (below hn (fun i => R i / (x i).prod) (fun j => (next (y j):ℝ))).localRight
    (fun j => y j ≠ [])
  apply ((Rect.right (fun j => y j = [])).or b (fun _ _ h e => e.1 h)).iff
  intro i j
  rw [div_lt_iff₀ (c i),mul_comm (next (y j):ℝ)]
  unfold Stops
  tauto

def cost (n : ℕ) : ℕ → ℝ
  | 0 => n * ((1+n) * (n * ((n:ℝ)+n)))
  | j+1 => 1 + (n*(n*cost n j) + n*(n*(n*cost n j)))

theorem base_cost (hn : Fintype.card X < 2^n) (hP : ∀ p ∈ P, Nat.Prime p)
    (cx : ∀ i, Chain P z (x i)) (cy : ∀ j, Chain P z (y j))
    (a : ∀ i, 0 < A i) (b : ∀ j, 0 < B j) (r : ∀ i, ((x i).prod:ℝ) ≤ R i) (u : Bool) :
    Rect (cost n 0) (fun i j => Graph P z 0 u (R i) (A i*B j) (x i) (y j)) := by
  have pp := fun i => (cx i).positive hP
  have l := above hn (fun i => low z (x i)) (fun j => next (y j))
  have m := stops_cost hn pp R y
  have o := left_cut hn (fun i => score u (x i)) a B
  have p := last_cut hn b pp A y u
  exact (l.and (m.and (o.and p))).iff fun i j => (graph_zero hP (cx i) (cy j) (r i)).symm

theorem graph_cost (hn : Fintype.card X < 2^n) (hP : ∀ p ∈ P, Nat.Prime p)
    (cx : ∀ i, Chain P z (x i)) (cy : ∀ j, Chain P z (y j))
    (a : ∀ i, 0 < A i) (b : ∀ j, 0 < B j) (r : ∀ i, ((x i).prod:ℝ) ≤ R i)
    (u : Bool) (m : ℕ) :
    Rect (cost n m) (fun i j => Graph P z m u (R i) (A i*B j) (x i) (y j)) := by
  induction m generalizing x y A B R u with
  | zero => exact base_cost hn hP cx cy a b r u
  | succ m ih =>
    have px := fun i => next_pos hP (cx i)
    have py := fun j => next_pos hP (cy j)
    have vl := ih (fun i => tail_chain (cx i)) cy
      (fun i => div_pos (a i) (px i)) b (fun i => tail_fit hP (cx i) (r i)) (!u)
    have vr := ih cx (fun j => tail_chain (cy j)) a
      (fun j => div_pos (b j) (py j)) r (!u)
    have tl := left_cut hn (fun i => slot u (next (x i))) a B
    have tr := right_cut hn (fun j => slot u (next (y j))) A b
    have ll := (above hn (fun i => next (x i)) (fun j => next (y j))).and
      ((tl.and vl).localLeft fun i => (next (x i):ℝ) ≤ R i)
    have rr := (below hn (fun i => next (x i)) (fun j => next (y j))).and
      ((below hn R (fun j => (next (y j):ℝ))).and (tr.and vr))
    have step := ll.or rr (fun _ _ l h => l.1.not_ge h.1.le)
    have nil := (Rect.right (fun j => y j = [])).localLeft (fun i => x i = [])
    rw [cost]
    apply (nil.or step ?_).iff
    · intro i j
      rw [graph_step hP (cx i) (cy j) (mul_pos (a i) (b j))]
      simp only [div_mul_eq_mul_div,← mul_div_assoc]
    · rintro i j ⟨hx,hy⟩ (h|h)
      · simpa [hx,hy] using h.1
      · simpa [hx,hy] using h.1

omit [Fintype X] in
theorem cost_bound (hn : 1 ≤ n) (m : ℕ) : cost n m ≤ (2*(n:ℝ))^(3*m+4) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  induction m with
  | zero =>
    rw [cost]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right one (show 0 ≤ (n:ℝ)^3 by positivity),
      show 0 ≤ (n:ℝ)^4 by positivity]
  | succ m ih =>
    let U := (2*(n:ℝ))^(3*m+4)
    have hu : 1 ≤ U := one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*n)
    have h2 : (n:ℝ)^2*U ≤ (n:ℝ)^3*U :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by decide)) (by linarith)
    have h3 : 1 ≤ (n:ℝ)^3*U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) hu
    rw [cost,show 3*(m+1)+4 = 3*m+4+3 by omega,pow_add]
    calc
      _ ≤ 1 + (n*(n*U) + n*(n*(n*U))) := by gcongr
      _ ≤ U*(2*(n:ℝ))^3 := by nlinarith only [h2,h3]


end
end Erdos287.Scheme13SignSplit
