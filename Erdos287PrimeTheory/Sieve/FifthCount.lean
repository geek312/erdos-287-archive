import Erdos287PrimeTheory.Sieve.FifthTransfer
import Erdos287PrimeTheory.Sieve.RoughCountBounds

open Filter Finset
open scoped Topology Classical
namespace Erdos287PrimeTheory.FifthSieve

/-- Prime p in the reversed fifth-root orientation, with the parity fiber retained. -/
theorem fifth_count : ∀ᶠ N : ℕ in atTop, (104/100:ℝ)*N/(Real.log N)^2 ≤
    ((((Ioc N (2*N)).filter Nat.Prime).filter
      (fun p => p%4=1 ∧ N < ((p+1)/2).minFac^5)).card : ℝ) :=
  fifth_of_polynomial RoughSieve.fifth_polynomial

theorem fifth_count_closed : ∀ᶠ N : ℕ in atTop, (104/100:ℝ)*N/(Real.log N)^2 ≤
    ((((Icc N (2*N)).filter Nat.Prime).filter (fun p => N < ((p+1)/2).minFac^5)).card : ℝ) := by
  filter_upwards [fifth_count] with N h
  apply h.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hb,hcut⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hb
  obtain ⟨hn,hm⟩ := Finset.mem_Ioc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.le,hm⟩,hp⟩,hcut.2⟩

end Erdos287PrimeTheory.FifthSieve
