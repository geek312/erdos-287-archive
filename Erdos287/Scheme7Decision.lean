import Erdos287.Scheme7ElevenMoments

/-!
# A finite decision procedure from a specified moment threshold

Only finite intervals, exact rationals and finite sets occur in the test.
The equivalence is conditional on the moment supply beginning at a given
index. The procedure is exhaustive and makes no claim of practical cost.
-/

namespace Erdos287.Scheme7

/-- Bounded version of all four conditions on a representation. -/
def exceptionalSetTest (A : Finset ℕ) : Bool :=
  if h : A.Nonempty then
    decide ((∀ a ∈ A, 2 ≤ a) ∧ (∑ a ∈ A, (1 : ℚ) / a) = 1 ∧
      ∀ j ∈ Finset.Ico (A.min' h) (A.max' h), j ∈ A ∨ j + 1 ∈ A)
  else false

theorem exceptionalSetTest_iff (A : Finset ℕ) :
    exceptionalSetTest A = true ↔ IsExceptionalSet A := by
  unfold exceptionalSetTest
  split
  next h =>
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨two, sum, gap⟩
      exact ⟨h, two, sum, fun j lo hi => gap j (Finset.mem_Ico.mpr ⟨lo, hi⟩)⟩
    · intro hA
      exact ⟨hA.two_le, hA.sum_inv_eq_one, fun j hj =>
        hA.gap_le_two j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2⟩
  next h =>
    exact ⟨fun e => by contradiction, fun hA => (h hA.nonempty).elim⟩

/-- Return true if no subset of the integers from 2 to B-1 is exceptional. -/
def noExceptionalBelow (B : ℕ) : Bool :=
  decide (((Finset.Icc 2 (B - 1)).powerset.filter (fun A => exceptionalSetTest A = true)) = ∅)

theorem noExceptionalBelow_iff (B : ℕ) :
    noExceptionalBelow B = true ↔ ∀ M < B, ¬ ExceptionalMax M := by
  unfold noExceptionalBelow
  rw [decide_eq_true_eq, Finset.filter_eq_empty_iff]
  constructor
  · rintro clean M small ⟨A, hA, rfl⟩
    apply clean _ ((exceptionalSetTest_iff A).mpr hA)
    apply Finset.mem_powerset.mpr
    intro a ha
    have := A.le_max' a ha
    exact Finset.mem_Icc.mpr ⟨hA.two_le a ha, by omega⟩
  · intro clean A inside hit
    have hA := (exceptionalSetTest_iff A).mp hit
    have bounds := Finset.mem_Icc.mp
      ((Finset.mem_powerset.mp inside) (A.max'_mem hA.nonempty))
    exact clean (A.max' hA.nonempty) (by omega) ⟨A, hA, rfl⟩

/-- The finite test decides nonexistence for all maxima as soon as the
moment estimates are available above the supplied starting point. -/
theorem erdos287_decidable_below_M11 {m : ℕ} (F : ElevenArray m)
    {N₀ : ℕ} (supply : ElevenMomentSupply F N₀) :
    noExceptionalBelow (M11 F N₀) = true ↔ ∀ M, ¬ ExceptionalMax M := by
  rw [noExceptionalBelow_iff]
  constructor
  · intro clean M
    rcases lt_or_ge M (M11 F N₀) with small | large
    · exact clean M small
    · exact not_exceptionalMax_ge_M11 F supply large
  · exact fun clean M _ => clean M

end Erdos287.Scheme7
