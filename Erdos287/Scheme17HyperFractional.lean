import Erdos287.Scheme17HyperCapacity

namespace Erdos287.Scheme17Hyper
open Finset Scheme14Cycles Scheme15Pin Scheme16Component
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000


variable {E : Type*} [DecidableEq E] {V : Finset E} {H : Finset (Finset E)}

def Cover (V : Finset E) (H : Finset (Finset E)) (x : E → ℚ) : Prop :=
  (∀ e ∈ V, 0 ≤ x e) ∧ ∀ B ∈ H, 1 ≤ ∑ e ∈ B, x e

def Packing (V : Finset E) (H : Finset (Finset E)) (y : Finset E → ℚ) : Prop :=
  (∀ B ∈ H, 0 ≤ y B) ∧
  ∀ e ∈ V, (∑ B ∈ H, if e ∈ B then y B else 0) ≤ 1

variable {x : E → ℚ} {y : Finset E → ℚ}

theorem weak_duality (h : Valid V H) (u : Cover V H x) (p : Packing V H y) :
    ∑ B ∈ H, y B ≤ ∑ e ∈ V, x e := by
  calc
    _ ≤ ∑ B ∈ H, ∑ e ∈ V, x e * (if e ∈ B then y B else 0) := by
      apply sum_le_sum
      intro B hb
      simp only [mul_ite,mul_zero,←sum_filter,←sum_mul]
      have eq : V.filter (· ∈ B) = B := by
        ext e
        exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨(h _ hb).1 a,a⟩⟩
      rw [eq]
      exact le_mul_of_one_le_left (p.1 _ hb) (u.2 _ hb)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      rw [←mul_sum]
      exact mul_le_of_le_one_right (u.1 _ he) (p.2 _ he)

theorem fractional_to_transversal (h : Valid V H) (p : Packing V H y) :
    ∑ B ∈ H, y B ≤ (transversalNumber V H:ℚ) := by
  obtain ⟨T,sub,t,eq⟩ := minimum h
  let x := fun e => if e ∈ T then (1:ℚ) else 0
  have u : Cover V H x := by
    refine ⟨by intro e _;unfold x;split <;>norm_num,?_⟩
    intro B hb
    obtain ⟨i,ib,it⟩ := t _ hb
    refine le_trans ?_ (single_le_sum (f:=x) (by intro e _;unfold x;split <;>norm_num) ib)
    simp [x,it]
  refine (weak_duality h u p).trans_eq ?_
  have g : V.filter (· ∈ T) = T := by
    ext j
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨sub a,a⟩⟩
  simp only [x,sum_boole,g,eq]

/-- A weighted cover by blocks, each with its own admissible rank. The
usual clique and forbidden-triple certificates have ranks one and two. -/
theorem fractional_rank {I : Finset E} (s : I ⊆ V) (r : Finset E → ℕ)
    (u : ∀ B ∈ H, (I.filter (· ∈ B)).card ≤ r B)
    (yp : ∀ B ∈ H, 0 ≤ y B)
    (p : ∀ e ∈ V, 1 ≤ ∑ B ∈ H, if e ∈ B then y B else 0) :
    (I.card:ℚ) ≤ ∑ B ∈ H, (r B:ℚ)*y B := by
  calc
    _ = ∑ _e ∈ I, (1:ℚ) := by simp
    _ ≤ ∑ e ∈ I, ∑ B ∈ H, if e ∈ B then y B else 0 :=
      sum_le_sum fun e he => p e (s he)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro B hb
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u B hb)) (yp B hb)

theorem forbidden_rank {I : Finset E} (f : FreeSet H I) (B : Finset E) (hb : B ∈ H) :
    (I.filter (· ∈ B)).card ≤ B.card - 1 := by
  have s : (I.filter (· ∈ B)) ⊆ B := fun _ he => (mem_filter.mp he).2
  have n : ¬ B ⊆ I.filter (· ∈ B) := fun a => f _ hb (a.trans (filter_subset _ _))
  exact Nat.le_pred_of_lt (card_lt_card ⟨s,n⟩)

variable {P S : Type*} [DecidableEq P] [DecidableEq S]
    {rows : E → Finset P} {site : E → P → S} {allowed : P → Finset (Finset S)}
    {D : Finset E} {p : P}

theorem fractional_capacity (h : Valid (vertices rows D p) H)
    (g : Incompatible rows site allowed D p H) (u : Packing (vertices rows D p) H y) :
    (capacity rows site allowed D p:ℚ) + ∑ B ∈ H, y B ≤ (vertices rows D p).card := by
  have a := fractional_to_transversal h u
  have b := (capacity_hypergraph h g).1
  have t := (Nat.add_le_add_left b (transversalNumber (vertices rows D p) H))
  rw [add_comm _ (independence _ _),hypergraph_identity h] at t
  rw [add_comm]
  exact (add_le_add_left a _).trans (by exact_mod_cast t)

end
end Erdos287.Scheme17Hyper

