import Erdos287.EbadiShiftSingles

namespace Erdos287.Scheme17Steps
open Finset Filter Real Scheme2 Scheme3 EbadiShift
open Erdos287PrimeTheory.EbadiLocal
noncomputable section

def emptyStarts (N h : ℕ) : Finset ℕ :=
  (Icc N (2*N)).filter fun x => ∀ p ∈ Ioc x (x+h), ¬Nat.Prime p

/-- A constant-density consequence of dyadic almost-all prime estimates.
Only exponents strictly below 0.99 are tested. -/
def DyadicAlmostAll (θ : ℝ) : Prop :=
  ∀ γ : ℝ, θ < γ → γ < 99/100 →
    ∀ᶠ X : ℕ in atTop, 64*(emptyStarts X (length X γ)).card ≤ X

theorem three_dyadic_intervals {M h : ℕ} (large : 10 ≤ M) (hh : 1 ≤ h)
    (s : ∀ N ∈ ({M/5,2*(M/5),4*(M/5)} : Finset ℕ),
      64*(emptyStarts N h).card ≤ N) :
    AlmostAllShortIntervalPrimes M (2*h) := by
  let X := M/5
  let E := fun N => emptyStarts N h
  have a : 64*(E X).card ≤ X := s _ (by simp [X])
  have b : 64*(E (2*X)).card ≤ 2*X := s _ (by simp [X])
  have c : 64*(E (4*X)).card ≤ 4*X := s _ (by simp [X])
  have u := card_union_le (E X) (E (2*X) ∪ E (4*X))
  have v := card_union_le (E (2*X)) (E (4*X))
  refine ⟨by omega, ?_⟩
  rw [show 2*h/2 = h by omega]
  apply le_trans (b := (E X ∪ (E (2*X) ∪ E (4*X))).card)
  · apply card_le_card
    intro x hx
    simp only [E, emptyStarts, mem_union, mem_filter, mem_Icc] at *
    rcases hx with ⟨⟨l,r⟩,w⟩
    by_cases h₁ : x ≤ 2*X
    · exact Or.inl ⟨⟨l,h₁⟩,w⟩
    by_cases h₂ : x ≤ 4*X
    · exact Or.inr (Or.inl ⟨by omega,w⟩)
    exact Or.inr (Or.inr ⟨by unfold X at *; omega,w⟩)
  · unfold X at *
    omega

theorem dyadic_transfer {θ : ℝ} (hθ : 0 ≤ θ) (u : θ < 99/100)
    (p : DyadicAlmostAll θ) : SparseEmptyIntervals θ := by
  intro ε pe _
  let γ := min (θ+ε) ((θ+99/100)/2)
  have lo : θ < γ := lt_min (by linarith) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (p γ lo
    ((min_le_right _ _).trans_lt (by linarith)))
  filter_upwards [eventually_ge_atTop (5*N+10)] with M hm
  have hp : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  apply three_dyadic_intervals (by omega)
  · apply Nat.le_floor
    push_cast
    exact one_le_rpow hp (by linarith)
  intro X hx
  simp only [mem_insert,mem_singleton] at hx
  have b : length X γ ≤ length M (θ+ε) :=
    Nat.floor_mono ((rpow_le_rpow (Nat.cast_nonneg X)
      (by exact_mod_cast (show X ≤ M by omega)) (hθ.trans lo.le)).trans
      (rpow_le_rpow_of_exponent_le hp (min_le_left _ _)))
  apply le_trans _ (hN X (by omega))
  gcongr
  intro x h
  obtain ⟨l,k⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨l,fun i r => k i (Ioc_subset_Ioc_right (Nat.add_le_add_left b _) r)⟩

theorem huxley_five_sixths (p : DyadicAlmostAll (1/6)) : Gains (1/6) :=
  one_prime_transfer (by norm_num) (dyadic_transfer (by norm_num) (by norm_num) p)

theorem guth_maynard_thirteen_fifteenths (p : DyadicAlmostAll (2/15)) :
    Gains (2/15) :=
  one_prime_transfer (by norm_num) (dyadic_transfer (by norm_num) (by norm_num) p)

end
end Erdos287.Scheme17Steps
