import Erdos287.Scheme15RowFill

/-! A constant deletion budget for a dense row.
The density parameter C is the reciprocal of a lower density bound,
rounded upwards. -/
namespace Erdos287.Scheme15Row
open Finset Scheme14Digit
noncomputable section
set_option maxHeartbeats 1200000

variable {p V C : ℕ} {U T : Finset ℕ}

def budget (C : ℕ) := (8*C)^3+1

theorem fiber_size [Fact p.Prime] (bound : ∀ j ∈ T, j ≤ V) (a : ZMod p) :
    (T.filter (fun j : ℕ => (j:ZMod p)⁻¹ = a)).card ≤ V/p+1 := by
  rw [← card_range (V/p+1)]
  apply card_le_card_of_injOn (fun j => j/p)
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound j (mem_filter.mp hj).1)))
  · intro i hi j hj e
    have eq : (i:ZMod p) = (j:ZMod p) :=
      inv_injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have r := congrArg ZMod.val eq
    rw [ZMod.val_natCast,ZMod.val_natCast] at r
    change i/p = j/p at e
    rw [← Nat.div_add_mod i p,← Nat.div_add_mod j p,e,r]

theorem dense_image [Fact p.Prime] (pv : p ≤ V)
    (density : V ≤ 4*C*T.card) (bound : ∀ j ∈ T, j ≤ V) :
    p ≤ (8*C)*(T.image (fun j : ℕ => (j:ZMod p)⁻¹)).card := by
  let A := T.image (fun j : ℕ => (j:ZMod p)⁻¹)
  have mult : T.card ≤ (V/p+1)*A.card := card_le_mul_card_image (f:=fun j : ℕ => (j:ZMod p)⁻¹) T (V/p+1) (fun a _ => fiber_size bound a)
  have idx := Nat.div_mul_le_self V p
  have fact : p*(V/p+1) ≤ 2*V := by rw [Nat.mul_add,Nat.mul_one,mul_comm p];omega
  apply Nat.le_of_mul_le_mul_right _ ((Fact.out : p.Prime).pos.trans_le pv)
  calc
    p*V ≤ p*(4*C*((V/p+1)*A.card)) :=
      Nat.mul_le_mul_left p (density.trans (Nat.mul_le_mul_left _ mult))
    _ = 4*C*(p*(V/p+1))*A.card := by ring
    _ ≤ 4*C*(2*V)*A.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fact)
    _ = 8*C*A.card*V := by ring

private theorem portion {k t u : ℕ}
    (large : 4*C*(k+2) ≤ V) (density : V ≤ C*u)
    (part : u ≤ 2*t+2*(k+2)) : V ≤ 4*C*t := by
  have h := density.trans (Nat.mul_le_mul_left C part)
  linarith only [h,large]

theorem inverse_coverage (hp : p.Prime) (pv : p ≤ V) (hc : 0 < C)
    (large : 4*C*(budget C+1) ≤ V) (density : V ≤ C*U.card)
    (safe : ∀ j ∈ U, j ≤ V ∧ ¬ p ∣ j) : Covers p U (budget C) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ℕ → ZMod p := fun j : ℕ => (j:ZMod p)⁻¹
  let k := (8*C)^3
  change 4*C*(k+2) ≤ V at large
  obtain ⟨S,sub,cut⟩ := exists_subset_card_eq (show U.card/2 ≤ U.card by omega)
  let W := U \ S
  have wc : W.card = U.card - S.card := card_sdiff_of_subset sub
  have start : p ≤ 8*C*(S.image f).card :=
    dense_image pv (portion large density (by omega)) (fun j hj => (safe _ (sub hj)).1)
  have many : ∀ T ⊆ W, W.card ≤ T.card + k → p ≤ 8*C*(T.image f).card := by
    intro T hT size
    exact dense_image pv (portion large density (by omega))
      (fun j hj => (safe _ (mem_sdiff.mp (hT hj)).1).1)
  have nz : ∀ j ∈ W, f j ≠ 0 := by
    intro j hj
    apply inv_ne_zero
    exact fun e => (safe j (mem_sdiff.mp hj).1).2 ((ZMod.natCast_eq_zero_iff j p).mp e)
  intro x
  obtain ⟨b,hb,T,ht,sz,e⟩ := fill f x k (S.image f) W (by positivity : 0 < 8*C)
    nz many start (Nat.le_add_left _ _)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have hn : j ∉ T := fun h => (mem_sdiff.mp (ht h)).2 hj
  refine ⟨insert j T,insert_subset (sub hj) (ht.trans sdiff_subset),?_,?_⟩
  · rw [card_insert_of_notMem hn]
    exact Nat.succ_le_succ sz
  · rw [sum_insert hn]
    exact e

end
end Erdos287.Scheme15Row
