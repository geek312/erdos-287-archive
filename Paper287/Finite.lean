import Erdos287.Scheme2ParityLock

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
  have wsub : W ⊆ A.erase M := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    have lo : n + 1 ≤ M := A.le_max' _ hb
    exact mem_erase.mpr ⟨by omega, ha⟩
  have bmem (n : ℕ) (hn : n ∈ B) : L + 1 < n ∧ n ≤ M ∧ n ∉ A := by
    obtain ⟨hn',ha⟩ := mem_sdiff.mp hn
    obtain ⟨g,f⟩ := mem_Ioc.mp hn'
    have ne : n ≠ A.min' h.nonempty := fun e => ha (e.symm ▸ A.min'_mem h.nonempty)
    exact ⟨by omega, f, ha⟩
  have shift : (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) =
      ∑ n ∈ A.erase M \ W, (1 : ℚ) / n := by
    refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨a,b,c⟩ := bmem n hn
      have ne : n - 1 + 1 ∉ A := by rwa [Nat.sub_add_cancel (by omega)]
      have ha := (h.gap_le_two (n-1) (by omega) (show n - 1 < M by omega)).resolve_right ne
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,ha⟩, fun hw => ne (mem_filter.mp hw).2⟩
    · intro i hi j hj e
      have ai := (bmem i hi).1
      have aj := (bmem j hj).1
      omega
    · intro i hi
      obtain ⟨hi',hw⟩ := mem_sdiff.mp hi
      obtain ⟨ne,ha⟩ := mem_erase.mp hi'
      obtain ⟨a,b⟩ := mem_Ioc.mp (cover ha)
      have no : i + 1 ∉ A := fun hnext => hw (mem_filter.mpr ⟨ha,hnext⟩)
      exact ⟨i+1, mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,no⟩,by omega⟩
    · intro n hn
      have a := (bmem n hn).1
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have first : (∑ n ∈ W, (1 : ℚ) / n) + (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) =
      1 - 1 / (M : ℚ) := by
    rw [shift, add_comm, sum_sdiff wsub, sum_erase_eq_sub (show M ∈ A from A.max'_mem _),
      h.sum_inv_eq_one]
  refine ⟨first, ?_⟩
  have split : (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) * (n - 1))) =
      (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) - (∑ n ∈ B, (1 : ℚ) / n) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have an := (bmem n hn).1
    have p : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    have a : 0 < (n : ℚ) := by linarith
    have b : 0 < (n : ℚ) - 1 := by linarith
    field_simp
    ring
  have mass : (∑ n ∈ B, (1 : ℚ) / n) = (∑ n ∈ Ioc L M, (1 : ℚ) / n) - 1 := by
    rw [show B = Ioc L M \ A from rfl, sum_sdiff_eq_sub cover, h.sum_inv_eq_one]
  rw [split, mass]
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
