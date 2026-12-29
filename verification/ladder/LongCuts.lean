import verification.ladder.LongChain
import Erdos287

/-! The ladder uses a dyadic target as well as a decimal target.
The small-arity conclusion uses the quadratic envelope at the far end. -/
namespace Erdos287.LongPower
open Erdos287GapTheory
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 11000

theorem of_span (run : Power.Span (224 * 10^1998) (4 * 10^3011))
    {A : Finset ℕ} (h : IsExceptionalSet A) :
    17292 * 10^3007 < A.card ∧ 4 * 10^3011 < A.max' h.nonempty := by
  have lo := Power.ordered_max h.ordered ⟨A,h,rfl⟩
  have hi : 4 * 10^3011 < A.max' h.nonempty :=
    lt_of_not_ge (fun le => run _ lo le ⟨A,h,rfl⟩)
  have har : 10000 * (17292 * 10^3007) < 10000 * A.card := by
    rw [show 10000 * (17292 * 10^3007) = 4323 * (4 * 10^3011) by decide +kernel]
    exact (Nat.mul_lt_mul_of_pos_left hi (by decide)).trans (Power.sharp_density h)
  exact ⟨Nat.lt_of_mul_lt_mul_left har,hi⟩

theorem max_or_arity {k : ℕ} (n : Fin k → ℕ) (hk : 2 ≤ k)
    (hs : StrictMono n) (hf : 1 < n ⟨0,by omega⟩) (h1 : ∑ i, 1/(n i:ℚ) = 1)
    (cuts : ∀ {M : ℕ}, Exceptional k M → 17292 * 10^3007 < k ∧ 4 * 10^3011 < M)
    (bound : k ≤ 17292 * 10^3007 ∨ n ⟨k-1,by omega⟩ ≤ 4 * 10^3011) :
    ∃ i : Fin (k-1), 3 ≤ n ⟨i.val+1,by omega⟩ - n ⟨i.val,by omega⟩ := by
  by_contra! no
  have gap := (max_gap_le_iff (d:=2) n).mpr (fun i => by have := no i; omega)
  have h := cuts (M:=n ⟨k-1,by omega⟩) ⟨hk,n,hs,hf,h1,rfl,gap⟩
  exact bound.elim h.1.not_ge h.2.not_ge

theorem dyadic {k M : ℕ} (u : 17292 * 10^3007 < k ∧ 4 * 10^3011 < M) :
    2^10003 < k ∧ 2^10004 < M :=
  ⟨lt_trans (by decide +kernel) u.1,lt_trans (by decide +kernel) u.2⟩

theorem cutoff {A : Finset ℕ} (h : IsExceptionalSet A) :
    17292 * 10^3007 < A.card ∧ 4 * 10^3011 < A.max' h.nonempty := of_span chain h

theorem ordered {k M : ℕ} (h : Exceptional k M) :
    17292 * 10^3007 < k ∧ 4 * 10^3011 < M := by
  obtain ⟨A,hA,rfl,rfl⟩ := exceptional_iff_finset.mp h
  exact cutoff hA

theorem ordered_binary {k M : ℕ} (h : Exceptional k M) :
    2^10003 < k ∧ 2^10004 < M := dyadic (ordered h)

theorem gap {k : ℕ} (n : Fin k → ℕ) (hk : 2 ≤ k)
    (hs : StrictMono n) (hf : 1 < n ⟨0,by omega⟩) (h1 : ∑ i, 1/(n i:ℚ) = 1)
    (bound : k ≤ 17292 * 10^3007 ∨ n ⟨k-1,by omega⟩ ≤ 4 * 10^3011) :
    ∃ i : Fin (k-1), 3 ≤ n ⟨i.val+1,by omega⟩ - n ⟨i.val,by omega⟩ :=
  max_or_arity n hk hs hf h1 (fun h => ordered h) bound

end Erdos287.LongPower
