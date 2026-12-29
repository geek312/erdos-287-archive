import verification.Scheme13CapPack

/-! Exact recovery of a greedy split from its two projected lists. -/
namespace Erdos287.Scheme13Trace
open Finset Chen.LinearSieve Scheme10Far Scheme13RosserScore Scheme13CapPack
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {P : Finset ℕ} {p z j : ℕ} {u : Bool} {R D : ℝ} {xs ys ps : List ℕ}

def Graph (P : Finset ℕ) (z j : ℕ) (u : Bool) (R D : ℝ) (xs ys : List ℕ) :=
  ∃ ps, Chain P z ps ∧ score u ps < D ∧ assign j R ps = (xs,ys)

theorem next_lb (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z ps) :
    1 ≤ next ps := by
  cases ps with
  | nil => exact le_rfl
  | cons p ps => exact (hP p (chain_cons.mp h).1).one_lt.le

theorem next_le (h : Chain P z ps) (q : ℕ) (hq : q ∈ ps) : q ≤ next ps := by
  cases ps with
  | nil => simp at hq
  | cons p ps =>
    rcases List.mem_cons.mp hq with rfl|e
    · exact le_rfl
    · exact ((chain_cons.mp h).2.2.letters q e).2.le

theorem next_lt (h : Chain P z ps) (hz : 1 < z) : next ps < z := by
  cases ps with
  | nil => exact hz
  | cons p ps => exact (chain_cons.mp h).2.1

theorem tail_chain (h : Chain P z ps) : Chain P z ps.tail := h.sub (List.tail_sublist ps)

theorem next_pos (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z ps) :
    0 < (next ps:ℝ) := by
  exact_mod_cast next_lb hP h

theorem tail_fit (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z ps) (b : (ps.prod:ℝ) ≤ R) :
    (ps.tail.prod:ℝ) ≤ R/next ps := by
  rw [le_div_iff₀ (next_pos hP h),mul_comm]
  cases ps <;> simpa [next] using b

theorem step_score (hp : 0 < (p:ℝ)) :
    score u (p::ps) < D ↔ slot u p < D ∧ score (!u) ps < D/p := by
  rw [score,max_lt_iff,lt_div_iff₀ hp,mul_comm (p:ℝ)]

theorem prefixed (hp : p ∈ P) (hz : p < z) (c : Chain P z ps)
    (e : assign j R ps = (xs,ys)) (x : ∀ q ∈ xs, q < p) (y : ∀ q ∈ ys, q < p) :
    Chain P z (p :: ps) := by
  have a := pieces j R ps
  rw [e] at a
  refine chain_cons.mpr ⟨hp,hz,?_,c.order⟩
  intro q hq
  exact ⟨(c.letters q hq).1,(a.cover q hq).elim (x q) (y q)⟩

def low (z : ℕ) (xs : List ℕ) := xs.foldr min (z+2)

theorem low_iff (e : p < z+2) :
    p < low z xs ↔ ∀ q ∈ xs, p < q := by
  induction xs with
  | nil => simp [low,e]
  | cons q xs ih =>
    change p < min q (low z xs) ↔ _
    rw [lt_min_iff,ih,List.forall_mem_cons]

theorem join_iff (hP : ∀ p ∈ P, Nat.Prime p) (x : Chain P z xs) (y : Chain P z ys) :
    Chain P z (xs ++ ys) ↔ next ys < low z xs := by
  have a := next_lt (y.mono (Nat.le_add_right z 2)) (by omega)
  rw [low_iff a]
  constructor
  · intro t q hq
    by_cases h : ys = []
    · subst ys
      exact (hP q (x.letters q hq).1).one_lt
    · exact (List.pairwise_append.mp t.order).2.2 q hq _ (next_mem h)
  · intro e
    refine ⟨?_,List.pairwise_append.mpr ⟨x.order,y.order,?_⟩⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (x.letters q) (y.letters q)
    · intro q hq r hr
      exact (next_le y r hr).trans_lt (e q hq)

theorem graph_zero (hP : ∀ p ∈ P, Nat.Prime p) (x : Chain P z xs) (y : Chain P z ys)
    (b : (xs.prod:ℝ) ≤ R) :
    Graph P z 0 u R D xs ys ↔ next ys < low z xs ∧ Stops R xs ys ∧
      score u xs < D ∧ (xs.prod:ℝ) * score (turn u xs) ys < D := by
  have a : 0 < xs.prod := by exact_mod_cast x.positive hP
  have hr : 1 ≤ R := le_trans (by exact_mod_cast a) b
  constructor
  · rintro ⟨ps,h,t,e⟩
    obtain ⟨rfl,_,s⟩ := (contiguous_eq hP h hr).mp e
    rw [score_append,max_lt_iff] at t
    exact ⟨(join_iff hP x y).mp h,s,t⟩
  · rintro ⟨c,s,t⟩
    have h := (join_iff hP x y).mpr c
    exact ⟨xs++ys,h,by rw [score_append,max_lt_iff]; exact t,
      (contiguous_eq hP h hr).mpr ⟨rfl,b,s⟩⟩


theorem graph_step (hP : ∀ p ∈ P, Nat.Prime p) (x : Chain P z xs) (y : Chain P z ys)
    (hd : 0 < D) :
    Graph P z (j+1) u R D xs ys ↔
      (xs = [] ∧ ys = []) ∨
      (next ys < next xs ∧ (next xs:ℝ) ≤ R ∧ slot u (next xs) < D ∧
        Graph P z j (!u) (R/next xs) (D/next xs) xs.tail ys) ∨
      (next xs < next ys ∧ R < next ys ∧ slot u (next ys) < D ∧
        Graph P z j (!u) R (D/next ys) xs ys.tail) := by
  constructor
  · rintro ⟨ps,h,t,e⟩
    cases ps with
    | nil =>
      rw [assign] at e
      exact Or.inl ⟨(Prod.mk.inj e).1.symm,(Prod.mk.inj e).2.symm⟩
    | cons p ps =>
      obtain ⟨hp,hz,c⟩ := chain_cons.mp h
      have a := (hP p hp).one_lt
      have q := (step_score (by exact_mod_cast (hP p hp).pos)).mp t
      rw [assign] at e
      split_ifs at e with le
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact Or.inr (Or.inl ⟨next_lt (c.sub (pieces j (R/p) ps).right) a,le,q.1,
          ps,c.mono hz.le,q.2,rfl⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact Or.inr (Or.inr ⟨next_lt (c.sub (pieces j R ps).left) a,not_le.mp le,q.1,
          ps,c.mono hz.le,q.2,rfl⟩)
  · rintro (⟨rfl,rfl⟩|⟨lt,le,slotOK,ps,c,t,e⟩|⟨lt,le,slotOK,ps,c,t,e⟩)
    · exact ⟨[],chain_nil _ _,hd,rfl⟩
    · cases xs with
      | nil => exact False.elim (lt.not_ge (next_lb hP y))
      | cons p xs =>
        obtain ⟨hp,hz,x'⟩ := chain_cons.mp x
        have pos : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).pos
        refine ⟨p::ps,prefixed hp hz c e (fun q hq => (x'.letters q hq).2)
          (fun q hq => (next_le y _ hq).trans_lt lt),(step_score pos).mpr ⟨slotOK,t⟩,?_⟩
        change (p:ℝ) ≤ R at le
        change assign j (R/p) ps = (xs,ys) at e
        rw [assign,if_pos le,e]
        rfl
    · cases ys with
      | nil => exact False.elim (lt.not_ge (next_lb hP x))
      | cons p ys =>
        obtain ⟨hp,hz,y'⟩ := chain_cons.mp y
        have pos : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).pos
        refine ⟨p::ps,prefixed hp hz c e (fun q hq => (next_le x _ hq).trans_lt lt)
          (fun q hq => (y'.letters q hq).2),(step_score pos).mpr ⟨slotOK,t⟩,?_⟩
        change R < (p:ℝ) at le
        change assign j R ps = (xs,ys) at e
        rw [assign,if_neg le.not_ge,e]
        rfl


end
end Erdos287.Scheme13Trace
