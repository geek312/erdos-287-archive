import Paper287.Walls

/-! Exact finite identities for the domain walls and the odd free-site construction.
All harmonic sums use rational arithmetic. -/

namespace Paper287
open Finset Erdos287 Erdos287.Scheme2

/-- Section 2. The missing set is indexed by its denominators, and each
unit gap by its lower endpoint. The second identity retains the exact
finite correction instead of replacing it by an integral estimate. -/
theorem domain_walls {A : Finset ℕ} (h : IsExceptionalSet A) :
    let L := A.min' h.nonempty - 1
    let M := A.max' h.nonempty
    let B := Ioc L M \ A
    let W := unitStepFinset A
    ((∑ n ∈ W, (1 : ℚ) / n) + (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) = 1 - 1 / (M : ℚ)) ∧
    ((∑ n ∈ W, (1 : ℚ) / n) + (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) * (n - 1))) =
      2 - (∑ n ∈ Ioc L M, (1 : ℚ) / n) - 1 / (M : ℚ)) := by
  intro L M B W
  have small := h.two_le _ (A.min'_mem h.nonempty)
  have amin : A.min' h.nonempty = L + 1 := by dsimp [L]; omega
  have cover : A ⊆ Ioc L M := by
    intro n hn
    have g := A.min'_le n hn
    exact mem_Ioc.mpr ⟨by omega, A.le_max' n hn⟩
  have cv : Cover L M A :=
    ⟨cover, amin ▸ A.min'_mem h.nonempty, A.max'_mem _,
      fun n hn hm => h.gap_le_two n (by omega) hm⟩
  obtain ⟨one,two⟩ := domain_walls_general cv
  rw [h.sum_inv_eq_one] at one two
  refine ⟨one, ?_⟩
  dsimp [W, B]
  linarith

/-- Section 4, Proposition 4.1(ii). Further deletions at eligible odd sites preserve both endpoints
and the adjacent-pair cover. Their rational mass has one exact target. -/
theorem free_bits {L M : ℕ} {B U : Finset ℕ}
    (span : L + 1 < M) (left : L + 1 ∉ B) (right : M ∉ B)
    (isolated : ∀ n ∈ B, n + 1 ∉ B)
    (free : ∀ n ∈ U, L + 1 < n ∧ n < M ∧ Odd n ∧
      n - 1 ∉ B ∧ n ∉ B ∧ n + 1 ∉ B) :
    let S := Ioc L M \ B
    let A := S \ U
    L + 1 ∈ A ∧ M ∈ A ∧
    (∀ n, L + 1 ≤ n → n < M → n ∈ A ∨ n + 1 ∈ A) ∧
    ((∑ n ∈ A, (1 : ℚ) / n) = 1 ↔ (∑ n ∈ U, (1 : ℚ) / n) =
      (∑ n ∈ S, (1 : ℚ) / n) - 1) := by
  intro S A
  have mem {n : ℕ} (h1 : L < n) (h2 : n ≤ M) (hb : n ∉ B) (hu : n ∉ U) : n ∈ A :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,hb⟩,hu⟩
  refine ⟨mem (by omega) span.le left (fun h => (lt_irrefl _ (free _ h).1)),
    mem (by omega) le_rfl right (fun h => lt_irrefl _ (free _ h).2.1), ?_, ?_⟩
  · intro n h1 h2
    by_cases hb : n ∈ B
    · right
      apply mem (by omega) (by omega) (isolated _ hb)
      intro hu
      have h := (free _ hu).2.2.2.1
      exact h (by simpa using hb)
    by_cases hu : n ∈ U
    · right
      obtain ⟨_,_,o,_,_,next⟩ := free n hu
      apply mem (by omega) (by omega) next
      intro hn
      have p := (free _ hn).2.2.1
      rw [Nat.odd_iff] at o p
      omega
    exact Or.inl (mem (by omega) h2.le hb hu)
  · have sub : U ⊆ S := by
      intro n hn
      obtain ⟨lo,hi,_,_,ok,_⟩ := free n hn
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,hi.le⟩,ok⟩
    rw [show A = S \ U from rfl, sum_sdiff_eq_sub sub]
    constructor <;> intro h <;> linarith

end Paper287
