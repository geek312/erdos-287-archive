import Erdos287PrimeTheory.EbadiVertical

namespace Erdos287PrimeTheory.Fusion
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

open Erdos287 Filter MeasureTheory Real
open scoped Topology

/-- The progression for q is 2q ≡ 1, with q itself prime. -/
def primeError (N d : ℕ) : ℝ :=
  (((band N).filter fun q => d ∣ 2*q-1).card:ℝ) - (band N).card/(Nat.totient d:ℝ)

abbrev OrderClass := ℕ → (ℕ → ℕ → ℝ) → Prop

def discrepancy (θ : ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∑ d ∈ moduli θ N, w N d * primeError N d

/-- An order is fixed for the entire sequence, before N varies. -/
def BFI_4_7_LinearClass (allowed : OrderClass) : Prop :=
  ∀ (k : ℕ) (w : ℕ → ℕ → ℝ), allowed k w →
    ∀ θ : ℝ, 0 < θ → θ < 4/7 → negligible (discrepancy θ w)

def BFITest (allowed : OrderClass) (f : ℕ → ℝ) : Prop :=
  ∃ (k : ℕ) (w : ℕ → ℕ → ℝ) (θ : ℝ) (main : ℕ → ℝ),
    allowed k w ∧ 0 < θ ∧ θ < 4/7 ∧ negligible main ∧
    ∀ᶠ N : ℕ in atTop, f N = main N + discrepancy θ w N

theorem bfi_test_transfer {allowed : OrderClass} {f : ℕ → ℝ}
    (b : BFI_4_7_LinearClass allowed) (h : BFITest allowed f) : negligible f := by
  obtain ⟨k,w,θ,m,a,p,z,o,h⟩ := h
  intro B c cp
  filter_upwards [h,negligible_add o (b k w a θ p z) B c cp] with N e g
  rwa [e]

theorem suboctave_of_ordered_tests {C : ℕ → Cut} {L : ℕ → ℕ → ℝ} {allowed : OrderClass}
    (a : ∀ᶠ N : ℕ in atTop, ∀ q ∈ band N, sieve (L N) (Chen.companion q) ≤ upper N (Chen.companion q))
    (b : BFI_4_7_LinearClass allowed)
    (p : ∀ f ∈ [typeI,smallProduct,longTail,shells], BFITest allowed (term C L f))
    (g : SmoothGain (gap C L)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  smoothed_suboctave_finiteness
    ⟨a,bfi_test_transfer b (p typeI (by simp)),bfi_test_transfer b (p smallProduct (by simp)),
     bfi_test_transfer b (p longTail (by simp)),bfi_test_transfer b (p shells (by simp))⟩ g

/-- Leaving the entire twist in place gives a direct criterion without a
distribution estimate. -/
def rawGap (w : ℕ → ℕ → ℝ) (N : ℕ) := T₁ N (w N) - triples N - T₂ N (w N)

theorem direct_smoothed_finiteness {w : ℕ → ℕ → ℝ}
    (hw : ∀ᶠ N : ℕ in atTop, ∀ q ∈ band N, w N (Chen.companion q) ≤ upper N (Chen.companion q))
    (g : SmoothGain (rawGap w)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply exceptional_finite_of_suboctave
  obtain ⟨B,c,cp,big⟩ := smooth_extract g
  obtain ⟨y,hy⟩ := eventually_atTop.mp
    (hw.and (ninth_negligible B (c/2) (by positivity)))
  filter_upwards [big,eventually_ge_atTop (y+2)] with X H hx
  obtain ⟨N,a,b,r⟩ := H
  refine ⟨N,a,b,Nat.pos_of_ne_zero fun z => ?_⟩
  obtain ⟨ok,err⟩ := hy N (by omega)
  have bound := chen_mobius_master N (by omega) _ ok
  rw [z,Nat.cast_zero] at bound
  rw [abs_of_nonneg (by positivity)] at err
  have ln := log_nonneg (by exact_mod_cast (show 1≤N by omega) : (1:ℝ)≤N)
  unfold rawGap at r
  linarith only [err,r,mul_le_mul_of_nonneg_right bound (pow_nonneg ln B)]

end
end Erdos287PrimeTheory.Fusion
