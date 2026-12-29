import Erdos287.Scheme13Packets

/-! The largest active stopping product encodes all the strict cutoffs
on a descending prime segment, even when its length is unbounded. -/
namespace Erdos287.Scheme13RosserScore
open Finset Chen.LinearSieve Scheme10Far
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {P : Finset ℕ} {z p : ℕ} {u : Bool} {D : ℝ} {ps qs : List ℕ}

def slot (u : Bool) (p : ℕ) := if u then (p : ℝ)^3 else 0

def score : Bool → List ℕ → ℝ
  | _, [] => 0
  | b, p :: xs => max (slot b p) ((p:ℝ) * score (!b) xs)

def turn : Bool → List ℕ → Bool
  | b, [] => b
  | b, _ :: xs => turn (!b) xs

theorem slot_nonneg (u : Bool) (p : ℕ) : 0 ≤ slot u p := by
  unfold slot
  split <;> positivity

theorem score_nonneg (u : Bool) (ps : List ℕ) : 0 ≤ score u ps := by
  cases ps
  · exact le_rfl
  · exact le_max_of_le_left (slot_nonneg _ _)

theorem score_append (u : Bool) (ps qs : List ℕ) :
    score u (ps ++ qs) = max (score u ps) ((ps.prod : ℝ) * score (turn u ps) qs) := by
  induction ps generalizing u with
  | nil => simp [turn,score,max_eq_right (score_nonneg _ _)]
  | cons p ps ih =>
    rw [List.cons_append,score,ih,score,List.prod_cons,Nat.cast_mul,turn]
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),max_assoc,mul_assoc]

structure Chain (P : Finset ℕ) (z : ℕ) (ps : List ℕ) : Prop where
  letters : ∀ q ∈ ps, q ∈ P ∧ q < z
  order : ps.Pairwise (· > ·)

theorem chain_nil (P : Finset ℕ) (z : ℕ) : Chain P z [] := ⟨by simp,by simp⟩

theorem chain_cons : Chain P z (p::ps) ↔ p ∈ P ∧ p < z ∧ Chain P p ps := by
  constructor
  · intro h
    have a := h.letters p (by simp)
    have b := List.pairwise_cons.mp h.order
    exact ⟨a.1,a.2,fun q hq => ⟨(h.letters q (by simp [hq])).1,b.1 q hq⟩,b.2⟩
  · rintro ⟨hp,hz,h⟩
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun q hq => (h.letters q hq).2,h.order⟩⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨hp,hz⟩
    · exact ⟨(h.letters q hq).1,(h.letters q hq).2.trans hz⟩

theorem rosser_cons :
    p::ps ∈ rosserTerms P z u D ↔ (u = false → (z:ℝ)^2 < D) ∧
      p ∈ P ∧ p < z ∧ ps ∈ rosserTerms P p (!u) (D/p) := by
  rw [rosserTerms]
  split_ifs with c
  · simp [c.1,c.2.not_gt]
  have stop : u = false → (z:ℝ)^2 < D := fun hu => lt_of_not_ge fun h => c ⟨hu,h⟩
  simp only [List.mem_cons,List.cons_ne_nil,false_or]
  constructor
  · intro h
    obtain ⟨q,_,e⟩ := List.mem_flatMap.mp h
    split_ifs at e with hq
    · obtain ⟨xs,hx,h⟩ := List.mem_map.mp e
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨stop,hq,q.isLt,hx⟩
    · simp at e
  · rintro ⟨_,hp,hz,h⟩
    apply List.mem_flatMap.mpr
    refine ⟨⟨p,hz⟩,List.mem_finRange _,?_⟩
    rw [if_pos hp]
    exact List.mem_map.mpr ⟨ps,h,rfl⟩

theorem slot_iff (h : 0 < D) (hp : 0 < (p:ℝ)) :
    ((!u) = false → (p:ℝ)^2 < D/p) ↔ slot u p < D := by
  cases u
  · simp [slot,h]
  · simp [slot,lt_div_iff₀ hp,pow_succ]

theorem rosser_iff (hP : ∀ p ∈ P, Nat.Prime p) (hD : 0 < D) :
    ps ∈ rosserTerms P z u D ↔ (u = false → (z:ℝ)^2 < D) ∧
      Chain P z ps ∧ score u ps < D := by
  induction ps generalizing z u D with
  | nil =>
    rw [rosserTerms]
    split_ifs with zt
    · simp [zt.1,zt.2.not_gt]
    · exact iff_of_true (List.mem_cons_self) ⟨fun h => lt_of_not_ge fun b => zt ⟨h,b⟩,
        chain_nil _ _,hD⟩
  | cons p ps ih =>
    rw [rosser_cons,chain_cons,score,max_lt_iff]
    by_cases hp : p ∈ P
    · have pos : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).pos
      rw [ih (div_pos hD pos),slot_iff hD pos,lt_div_iff₀ pos,mul_comm (score (!u) ps)]
      tauto
    · simp [hp]

theorem top_iff (R : RosserCut) :
    ps ∈ rosserTerms R.P R.z true R.D ↔ Chain R.P R.z ps ∧ score true ps < R.D := by
  rw [rosser_iff R.prime (zero_lt_one.trans R.level)]
  simp

theorem Chain.mono {a : ℕ} (h : Chain P z ps) (le : z ≤ a) : Chain P a ps :=
  ⟨fun p hp => ⟨(h.letters p hp).1,lt_of_lt_of_le (h.letters p hp).2 le⟩,h.order⟩

theorem Chain.sub (h : Chain P z ps) (s : qs.Sublist ps) : Chain P z qs :=
  ⟨fun p hp => h.letters p (s.subset hp), h.order.sublist s⟩

theorem Chain.positive (h : Chain P z ps) (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < (ps.prod:ℝ) := by
  exact_mod_cast List.prod_pos (fun p hp => (hP p (h.letters p hp).1).pos)

theorem Chain.inject (h : Chain P z ps) (k : Chain P z qs) (hP : ∀ p ∈ P, Nat.Prime p)
    (e : ps.prod = qs.prod) : ps = qs := by
  have a : ps.Perm qs :=
    (Nat.primeFactorsList_unique e (fun p hp => hP p (h.letters p hp).1)).trans
      (Nat.primeFactorsList_unique rfl (fun p hp => hP p (k.letters p hp).1)).symm
  exact List.Perm.eq_of_pairwise' (h.order.imp fun h => Nat.le_of_lt h)
    (k.order.imp fun h => Nat.le_of_lt h) a

end
end Erdos287.Scheme13RosserScore
