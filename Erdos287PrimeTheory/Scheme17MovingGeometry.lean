import Erdos287PrimeTheory.Scheme17MovingPieces

/-! Geometry of small products, the empty long tail, and finite shells. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {N B D r J : ℕ} {c : ℝ} {C : Cut}

/-- No size condition on the number of pairs D,r. The interval count is
uniform, and only nonempty shell rows in the excised region need be short. -/
structure Geometry (N J : ℕ) (C : Cut) : Prop where
  Upos : 1 ≤ C.U
  Usize : (C.U:ℝ) ≤ (N:ℝ)^(1/1000:ℝ)
  Wpos : 0 ≤ C.W
  Spos : 0 ≤ C.S
  Wsize : C.W ≤ (N:ℝ)^(9/10:ℝ)
  tail : (N:ℝ) ≤ C.W*C.S
  intervals : ∀ D r : ℕ, 0 < D → (D:ℝ) ≤ (N:ℝ)^(4/7:ℝ) →
    C.U < r → ¬smallP C D r → D*r ≤ N → Pieces N J (C.shell D r)
  length : ∀ D r s : ℕ, 0 < D → (D:ℝ) ≤ (N:ℝ)^(4/7:ℝ) →
    C.U < r → ¬smallP C D r → C.U < s → (s:ℝ) ≤ C.S → D*r*s ≤ N →
    C.shell D r s → (↑(D*r):ℝ) ≤ (N:ℝ)^(9/10:ℝ)

theorem Pieces.clip {P : ℕ → Prop} (h : Pieces N J P) (U : ℕ) {S : ℝ} (sp : 0 ≤ S) :
    Pieces N J (fun s => U < s ∧ (s:ℝ) ≤ S ∧ P s) := by
  obtain ⟨I,hI,apart,cover⟩ := h
  let cut := fun i : ℕ × ℕ => (max i.1 U,min i.2 ⌊S⌋₊)
  refine ⟨I.image cut,card_image_le.trans hI,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have sub (v : ℕ × ℕ) : Ioc (cut v).1 (cut v).2 ⊆ Ioc v.1 v.2 :=
      Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
    exact (apart a ha b hb (fun e => ne (congrArg cut e))).mono (sub _) (sub _)
  intro s hs
  dsimp only
  rw [cover s hs,← Nat.le_floor_iff sp]
  constructor
  · rintro ⟨lo,hi,i,mem,u⟩
    exact ⟨cut i,mem_image_of_mem _ mem,mem_Ioc.mpr
      ⟨max_lt (mem_Ioc.mp u).1 lo,le_min (mem_Ioc.mp u).2 hi⟩⟩
  rintro ⟨j,hj,h⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨l,u⟩ := mem_Ioc.mp h
  exact ⟨(max_lt_iff.mp l).2,(le_min_iff.mp u).2,i,hi,
    mem_Ioc.mpr ⟨(max_lt_iff.mp l).1,(le_min_iff.mp u).1⟩⟩

def selectedRow (C : Cut) (r : ℕ) (P : ℕ → Prop) :=
  selected C.U r (fun s => C.U < r ∧ C.U < s ∧ P s)

theorem tail_zero (h : Geometry N J C) (c : ℝ) (D r : ℕ) :
    column c N (D*r) (selectedRow C r (fun s => ¬smallP C D r ∧ C.S < s)) = 0 := by
  apply selected_empty
  intro s sn use
  have a : C.W < (↑(D*r):ℝ) := lt_of_not_ge use.2.2.1
  have b : C.S < (s:ℝ) := use.2.2.2
  have gt : C.W*C.S < (↑(D*r):ℝ)*s :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b.le h.Wpos (h.Spos.trans_lt b)
  have bad := h.tail.trans_lt gt
  rw [← Nat.cast_mul] at bad
  exact bad.not_ge (Nat.cast_le.mpr sn)

theorem small_product_bound (h : Geometry N J C) (e : Estimates c N C.U B)
    (dp : 0 < D) (rp : 0 < r) :
    |column c N (D*r) (selectedRow C r (fun _ => smallP C D r))| ≤
      3 * gain N B * wt (D*r) := by
  by_cases ok : C.U < r ∧ smallP C D r
  · have shape : Pieces N 1 (fun s => C.U < r ∧ C.U < s ∧ smallP C D r) := by
      simpa only [ok.1,ok.2,true_and,and_true] using lower_pieces N C.U
    have row : ShortRow N (D*r) := ⟨Nat.mul_pos dp rp,le_trans ok.2 h.Wsize⟩
    simpa only [Nat.cast_one,one_mul,selectedRow] using selected_bound (r:=r) e row shape
  have z : column c N (D*r) (selectedRow C r (fun _ => smallP C D r)) = 0 :=
    selected_empty fun _ _ v => ok ⟨v.1,v.2.2⟩
  have g := gain_nn (B:=B) e.logBound
  have tv := wt_nonneg (D*r)
  rw [z,abs_zero]
  positivity

theorem shell_bound (h : Geometry N J C) (e : Estimates c N C.U B)
    (dp : 0 < D) (ds : (D:ℝ) ≤ (N:ℝ)^(4/7:ℝ)) (rp : 0 < r) :
    |column c N (D*r) (selectedRow C r
      (fun s => ¬smallP C D r ∧ (s:ℝ) ≤ C.S ∧ C.shell D r s))| ≤
      J * (3 * gain N B * wt (D*r)) := by
  let P := fun s => C.U < r ∧ C.U < s ∧ ¬smallP C D r ∧ (s:ℝ) ≤ C.S ∧ C.shell D r s
  change |column c N (D*r) (selected C.U r P)| ≤ _
  by_cases any : ∃ s, D*r*s ≤ N ∧ P s
  · obtain ⟨s,sn,ru,su,out,ss,mem⟩ := any
    have row : ShortRow N (D*r) :=
      ⟨Nat.mul_pos dp rp,h.length D r s dp ds ru out su ss sn mem⟩
    have dn : D*r ≤ N := (Nat.le_mul_of_pos_right (D*r) (Nat.zero_le C.U |>.trans_lt su)).trans sn
    have shape : Pieces N J P := by
      unfold P
      simp only [ru,out,true_and,not_false_eq_true]
      exact (h.intervals D r dp ds ru out dn).clip C.U h.Spos
    exact selected_bound e row shape
  have z : column c N (D*r) (selected C.U r P) = 0 :=
    selected_empty fun s sn pass => any ⟨s,sn,pass⟩
  have g := gain_nn (B:=B) e.logBound
  have tv := wt_nonneg (D*r)
  rw [z,abs_zero]
  positivity

end Moving

end
end Erdos287PrimeTheory.Fusion
