import Erdos287PrimeTheory.SmallDenominators
import Erdos287PrimeTheory.DenominatorTransfer

namespace Erdos287PrimeTheory
open Erdos287GapTheory

private theorem consecutive_gap {k : ℕ} (n : Fin k → ℕ) (g : 3 ≤ max_gap k n) :
    ∃ i : Fin (k-1), 3 ≤ n ⟨i.val+1,by omega⟩ - n ⟨i.val,by omega⟩ := by
  by_contra! no
  have small := (max_gap_le_iff (d:=2) n).mpr (fun i => by have h := no i; omega)
  omega

/-- Every Egyptian-fraction representation with maximum at most 2·10²⁰⁰+1
has two consecutive denominators separated by at least three. -/
theorem erdos287_unconditional_up_to_2e200 {k : ℕ} (n : Fin k → ℕ) (hk : 2 ≤ k)
    (hs : StrictMono n) (hf : 1 < n ⟨0,by omega⟩)
    (hM : n ⟨k-1,by omega⟩ ≤ 2*10^200+1) (h1 : ∑ i, 1/(n i:ℚ) = 1) :
    ∃ i : Fin (k-1), 3 ≤ n ⟨i.val+1,by omega⟩ - n ⟨i.val,by omega⟩ := by
  apply consecutive_gap
  by_cases small : n ⟨k-1,by omega⟩ ≤ 157
  · exact small_denominator_gap hk n hs hf h1 small
  · exact gap_of_certified_maximum hk n hs hf h1 (by omega) hM

/-- The arity bound permits arbitrary maximum denominator. -/
theorem erdos287_arity_up_to_2e200 {k : ℕ} (n : Fin k → ℕ) (hk : 2 ≤ k)
    (hsize : k ≤ 2*10^200) (hs : StrictMono n) (hf : 1 < n ⟨0,by omega⟩)
    (h1 : ∑ i, 1/(n i:ℚ) = 1) :
    ∃ i : Fin (k-1), 3 ≤ n ⟨i.val+1,by omega⟩ - n ⟨i.val,by omega⟩ := by
  by_cases bound : n ⟨k-1,by omega⟩ ≤ 2*10^200+1
  · exact erdos287_unconditional_up_to_2e200 n hk hs hf bound h1
  · exact consecutive_gap n (gap_of_certified_arity_large_maximum hk n hs hf h1 hsize (by omega))

end Erdos287PrimeTheory