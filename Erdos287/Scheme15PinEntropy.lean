import Erdos287.Scheme15PinCapacity
import Erdos287.Scheme9PropagationPaths

/-! Entropy-forced pins and the passage from exceptional sets to
arithmetic row patterns. The lower endpoint L is a separate input. -/
namespace Erdos287.Scheme15Pin
open Finset Scheme4 Scheme9Paths Scheme14Cycles

variable {E P : Type*} [DecidableEq P] {A : Finset ℕ} {M t L q j m : ℕ}

def High (M m : ℕ) : Prop := (M:ℝ)/Real.exp 1 + 1 ≤ m ∧ m < M

def EntropyPin (M t q j : ℕ) : Prop :=
  ∃ m n p : ℕ, High M m ∧ Connects m (j*q) n ∧ p.Prime ∧
    M/t < p ∧ p ∣ n ∧ p ∉ entropyList M t

theorem high_hit (h : IsExceptionalSet A) (hm : A.max' h.nonempty = M)
    (hi : High M m) : m ∈ A ∨ m+1 ∈ A := by
  have a := (Scheme3.min_transcendental_sandwich h).2
  have z := (lt_div_iff₀' (Real.exp_pos 1)).mpr a
  rw [hm] at z
  have lo : A.min' h.nonempty ≤ m := by
    exact_mod_cast (show (A.min' h.nonempty : ℝ) ≤ m by linarith [hi.1])
  exact h.gap_le_two m lo (hi.2.trans_eq hm.symm)

theorem entropy_pin (h : IsExceptionalSet A) (hm : A.max' h.nonempty = M)
    (ht : 0 < t) (small : t^2 < M) (hq : 0 < q) (pin : EntropyPin M t q j) :
    j ∈ cofactorSet A q := by
  obtain ⟨m,n,p,hi,link,hp,large,d,absent⟩ := pin
  have hit := high_hit h hm hi
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := fun a ha =>
    ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha),(A.le_max' _ ha).trans_eq hm⟩
  have no : n ∉ A := fun hn =>
    absent (entropy_of_hit bounds h.sum_inv_eq_one ht small hp large hn d)
  rw [mem_cofactorSet hq]
  rcases link with ⟨e,rfl⟩ | ⟨rfl,e⟩
  · rw [e]
    exact hit.resolve_right no
  · rw [e]
    exact hit.resolve_left no

def arithOptions (L M q : ℕ) : Finset (Finset ℕ) :=
  (Icc (L/q+1) (M/q)).powerset.filter (q ∣ cofactorNumerator (M/q) ·)

theorem arith_mem {U : Finset ℕ} :
    U ∈ arithOptions L M q ↔
    U ⊆ Icc (L/q+1) (M/q) ∧ q ∣ cofactorNumerator (M/q) U := by
  rw [arithOptions,mem_filter,mem_powerset]

theorem arith_selected (h : IsExceptionalSet A) (hm : A.max' h.nonempty = M)
    (hl : L < A.min' h.nonempty) (hq : q.Prime) :
    cofactorSet A q ∈ arithOptions L M q := by
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := fun a ha =>
    ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha),(A.le_max' _ ha).trans_eq hm⟩
  have sub := cofactorSet_subset bounds hq.pos
  refine arith_mem.mpr ⟨?_,prime_dvd_cofactorNumerator (fun a ha => (bounds a ha).1)
    h.sum_inv_eq_one hq sub⟩
  intro j hj
  exact mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul hq.pos).mpr
    (hl.trans_le (A.min'_le _ ((mem_cofactorSet hq.pos).mp hj))),(mem_Icc.mp (sub hj)).2⟩

def ArithmeticEdges (M : ℕ) (prime : P → ℕ) (rows : E → Finset P)
    (site : E → P → ℕ) : Prop :=
  ∀ e, ∃ p ∈ rows e, ∃ r ∈ rows e, ∃ m : ℕ, High M m ∧
    Connects m (site e p * prime p) (site e r * prime r)

variable {prime : P → ℕ} {rows : E → Finset P} {site : E → P → ℕ} {pins : P → Finset ℕ}

omit [DecidableEq P] in
theorem arithmetic_realization (h : IsExceptionalSet A) (hm : A.max' h.nonempty = M)
    (hl : L < A.min' h.nonempty) (ht : 0 < t) (small : t^2 < M)
    (hp : ∀ p, (prime p).Prime) (forced : ∀ p, ∀ j ∈ pins p, EntropyPin M t (prime p) j)
    (edges : ArithmeticEdges M prime rows site) :
    Realizable rows site (prune (fun p => arithOptions L M (prime p)) pins) := by
  refine ⟨fun p => cofactorSet A (prime p),?_,?_⟩
  · intro p
    exact mem_filter.mpr ⟨arith_selected h hm hl (hp p),
      fun {j} hj => entropy_pin h hm ht small (hp p).pos (forced p j hj)⟩
  intro e
  obtain ⟨p,inc,r,inc',m,hi,link⟩ := edges e
  have hh := high_hit h hm hi
  have both : site e p * prime p ∈ A ∨ site e r * prime r ∈ A := by
    rcases link with ⟨a,b⟩|⟨b,a⟩
    · rwa [a,b]
    · rw [a,b]
      exact hh.symm
  rcases both with a|b
  · exact ⟨p,inc,(mem_cofactorSet (hp p).pos).mpr a⟩
  · exact ⟨r,inc',(mem_cofactorSet (hp r).pos).mpr b⟩

theorem arithmetic_pinned_obstruction (ht : 0 < t) (small : t^2 < M)
    (hp : ∀ p, (prime p).Prime) (forced : ∀ p, ∀ j ∈ pins p, EntropyPin M t (prime p) j)
    (edges : ArithmeticEdges M prime rows site)
    (lo : ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → L < A.min' h.nonempty)
    (bad : (∃ p, ¬ ∃ U ∈ arithOptions L M (prime p), pins p ⊆ U) ∨
      ∃ F : Finset E, (∑ p ∈ F.biUnion rows,
        capacity rows site (prune (fun p => arithOptions L M (prime p)) pins) F p) < F.card) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,hm⟩
  exact pinned_hall_obstruction bad (arithmetic_realization h hm (lo A h hm) ht small hp forced edges)

end Erdos287.Scheme15Pin
