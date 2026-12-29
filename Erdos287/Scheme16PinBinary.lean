import Erdos287.Scheme15BandGrid

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme16Pin
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

variable {U : Finset ℕ} {p V C n : ℕ}

/-- Represent the binary places on disjoint subsets of one list. -/
theorem binary_list (hp : p.Prime) (pv : p ≤ V) (hc : 0<C)
    (big : 4*(2*C)*(budget (2*C)+1) ≤ V)
    (dense : V ≤ C*U.card)
    (room : 2*C*(n*budget (2*C)) ≤ V)
    (safe : ∀ j ∈ U, j ≤ V ∧ ¬ p ∣ j) :
    ∃ R ⊆ U, R.card ≤ n*budget (2*C) ∧
       ∀ x : ℕ, x < 2^n → ∃ T ⊆ R, ∑ j ∈ T, (j:ZMod p)⁻¹ = (x:ZMod p) := by
  induction n with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    intro x hx
    rw [pow_zero] at hx
    exact ⟨∅,Subset.rfl,by simp [show x = 0 by omega]⟩
  | succ n ih =>
    have r : 2*C*(n*budget (2*C)) ≤ V :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ n))).trans room
    obtain ⟨R,sub,hR,cover⟩ := ih r
    have v : V ≤ 2*C*(U \ R).card := by
      have cut : (U \ R).card + R.card = U.card :=
        by rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
      have scale := Nat.mul_le_mul_left (2*C) hR
      rw [← cut, mul_add] at dense
      linarith only [dense,r,scale]
    obtain ⟨S,hS,s,e⟩ := inverse_coverage hp pv (by positivity) big v
      (fun j hj => safe j (mem_sdiff.mp hj).1) ((2^n:ℕ):ZMod p)
    refine ⟨R ∪ S,union_subset sub (hS.trans sdiff_subset),?_,?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hR s)
    intro x hx
    by_cases small : x < 2^n
    · obtain ⟨T,w,f⟩ := cover x small
      exact ⟨T,w.trans subset_union_left,f⟩
    rw [pow_succ] at hx
    obtain ⟨T,w,f⟩ := cover (x-2^n) (by omega)
    have ds : Disjoint T S := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hS b)).2 (w a)
    refine ⟨T ∪ S,union_subset_union w Subset.rfl,?_⟩
    rw [sum_union ds,f,e,← Nat.cast_add,Nat.sub_add_cancel (by omega)]

theorem bits_cost (hp : p.Prime) : ((Nat.log 2 p+1:ℕ):ℝ) ≤ 4*log p := by
  have l : log 2 ≤ log p :=
    log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have pow : (2:ℝ)^Nat.log 2 p ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero
  have e := log_le_log (by positivity) pow
  rw [Real.log_pow] at e
  push_cast
  nlinarith only [log_two_gt_d9,l,e,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 p)]

theorem reserve_list (hp : p.Prime) (pv : p ≤ V) (hc : 0<C)
    (big : 4*(2*C)*(budget (2*C)+1) ≤ V)
    (dense : V ≤ C*U.card)
    (room : 2*C*((Nat.log 2 p+1)*budget (2*C)) ≤ V)
    (safe : ∀ j ∈ U, j ≤ V ∧ ¬ p ∣ j) :
    ∃ R ⊆ U, (R.card:ℝ) ≤ 4*budget (2*C)*log p ∧ Covers p R R.card := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨R,r,c,h⟩ := binary_list hp pv hc big dense room safe
  refine ⟨R,r,(Nat.cast_le.mpr c).trans ?_,?_⟩
  · rw [Nat.cast_mul,mul_comm (4:ℝ),mul_assoc,mul_comm (budget (2*C):ℝ)]
    exact mul_le_mul_of_nonneg_right (bits_cost hp) (by positivity)
  intro x
  obtain ⟨T,t,q⟩ := h x.val (x.val_lt.trans (Nat.lt_pow_succ_log_self (by norm_num : 1<2) p))
  exact ⟨T,t,card_le_card t,q.trans (ZMod.natCast_zmod_val x)⟩

end
end Erdos287.Scheme16Pin

