import Erdos287.Scheme7Construction
import Erdos287.GroupedMoments

/-!
# The conditional eleven-group reduction

A uniform input on one specified array suffices. This file proves the
strict moment comparison and the overlap of consecutive rational windows.
The starting point of the analytic estimates is an explicit parameter.
-/

namespace Erdos287.Scheme7

open Scheme5

variable {m : ℕ}

/-- The first moment per unit mass is at least 144, and the ordered
within-group factorial moment satisfies the normalized bound with β = 3.58. -/
def ElevenMomentSupply (F : ElevenArray m) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ elevenWindow N, 0 ≤ w n) ∧
    ControlledMoments 144 (179/50) (elevenWindow N) w F.counts

/-- A single interval is excluded under the stated quantitative estimates. -/
theorem not_exceptionalMax_of_eleven_moments (F : ElevenArray m)
    {N M : ℕ} (ht : BThreshold (3 * F.U) < N)
    {w : ℕ → ℝ} (hw : ∀ n ∈ elevenWindow N, 0 ≤ w n)
    (hc : ControlledMoments 144 (179/50) (elevenWindow N) w F.counts)
    (hlo : 101 * (F.U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (F.U*N)) :
    ¬ ExceptionalMax M :=
  F.not_exceptionalMax_of_moments ht hw
    (moment_surplus_of_controlled (by decide) (by norm_num) (by norm_num) hc) hlo hhi

/-- Round up the first covered left endpoint. The adjacent windows overlap
once 1010(N+1) ≤ 1014N, which holds from N = 253. -/
def M11 (F : ElevenArray m) (N₀ : ℕ) : ℕ :=
  (101 * F.U * max N₀ (max (BThreshold (3 * F.U) + 1) 253) + 99) / 100

/-- The bound is conditional on an explicit starting point for the moments. -/
theorem not_exceptionalMax_ge_M11 (F : ElevenArray m)
    {N₀ : ℕ} (supply : ElevenMomentSupply F N₀)
    {M : ℕ} (large : M11 F N₀ ≤ M) : ¬ ExceptionalMax M := by
  let N := 100 * M / (101 * F.U)
  have up := F.scale_pos
  have pos : 0 < 101 * F.U := by omega
  have low : max N₀ (max (BThreshold (3 * F.U) + 1) 253) ≤ N := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    unfold M11 at large
    omega
  obtain ⟨w, hw, hc⟩ := supply N (by omega)
  apply not_exceptionalMax_of_eleven_moments F (N := N) (by omega) hw hc
  · rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · have rem : 100 * M < (N + 1) * (101 * F.U) :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self N)
    have size : 253 * F.U ≤ F.U * N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left F.U (by omega)
    rw [Nat.mul_comm (N+1), Nat.mul_assoc 101, Nat.mul_add F.U, Nat.mul_one] at rem
    omega

/-- The same cutoff bounds both the maximum denominator and the number of
denominators in an exceptional representation. -/
theorem ElevenGroupFinitenessReduction (F : ElevenArray m)
    {N₀ : ℕ} (supply : ElevenMomentSupply F N₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < M11 F N₀ :=
    lt_of_not_ge (fun h => not_exceptionalMax_ge_M11 F supply h hex)
  constructor
  · exact (Set.finite_Iio (M11 F N₀)).subset (fun _ h => bound h)
  · apply (Set.finite_Iio (M11 F N₀)).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)

end Erdos287.Scheme7
