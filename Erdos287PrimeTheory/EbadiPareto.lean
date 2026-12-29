import Erdos287PrimeTheory.EbadiCore
import Erdos287PrimeTheory.EbadiSmooth

namespace Erdos287PrimeTheory.Fusion
open Finset Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

open Erdos287 Filter MeasureTheory Real

def term (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) (f : Cut → ℕ → ℕ → ℤ) (N : ℕ) : ℝ :=
  ∑ q ∈ band N, applyRow (L N) (f (C N)) (companion q)

def gap (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) (N : ℕ) :=
  T₁ N (sieve (L N)) - triples N - term C L remPart N

/-- Explicit estimates still required after the algebraic reduction. -/
structure Excision (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) : Prop where
  major : ∀ᶠ N : ℕ in atTop, ∀ q ∈ band N, sieve (L N) (companion q) ≤ upper N (companion q)
  typeI_bound : negligible (term C L typeI)
  small_bound : negligible (term C L smallProduct)
  tail_bound : negligible (term C L longTail)
  shell_bound : negligible (term C L shells)

theorem exact_dyadic_partition (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) (N : ℕ) :
    T₂ N (sieve (L N)) = term C L typeI N + term C L smallProduct N +
      term C L longTail N + term C L shells N + term C L remPart N := by
  unfold T₂ term
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun q _ => pareto_partition _ _ _

theorem pareto_upper {C : ℕ → Cut} {L : ℕ → ℕ → ℝ} (h : Excision C L)
    (B : ℕ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, (primePairSet N).card = 0 → gap C L N * log N ^ B ≤ c*N := by
  have a : 0<c/6 := by positivity
  filter_upwards [h.major,h.typeI_bound B _ a,h.small_bound B _ a,h.tail_bound B _ a,
    h.shell_bound B _ a,ninth_negligible B _ a,eventually_ge_atTop (2:ℕ)] with N ma i s t r b n
  intro zero
  have z : 0 ≤ log N ^ B :=
    pow_nonneg (log_nonneg (by exact_mod_cast (show 1≤N by omega))) _
  have clean (v : ℝ) (p : |v| * log N ^ B ≤ c/6*N) : v * log N ^ B ≤ c/6*N :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) z).trans p
  have m := chen_mobius_master N (by omega) _ ma
  rw [zero,Nat.cast_zero,exact_dyadic_partition C L N] at m
  unfold gap
  linarith only [mul_le_mul_of_nonneg_right m z, clean _ i, clean _ s, clean _ t,
    clean _ r, clean _ b]

theorem exceptional_finite_of_suboctave
    (h : ∀ᶠ X : ℕ in atTop, ∃ N : ℕ, X ≤ N ∧ 4*N ≤ 5*X ∧ 0 < (primePairSet N).card) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp h
  have no {M : ℕ} (l : 700+5*x ≤ M) : ¬ExceptionalMax M := by
    obtain ⟨N,u,v,w⟩ := hx (M*2/5) (by omega)
    exact band_excludes (by omega) u (by omega) w
  constructor
  · apply (Set.finite_Iio (700+5*x)).subset
    exact fun _ hm => lt_of_not_ge fun a => no a hm
  · apply (Set.finite_Iio (700+5*x)).subset
    rintro _ ⟨A,hA,rfl⟩
    have sub : A ⊆ Icc 1 (A.max' hA.nonempty) := by
      intro j hj
      exact mem_Icc.mpr ⟨le_trans (by decide : 1≤2) (hA.two_le j hj),A.le_max' j hj⟩
    have b : A.card ≤ A.max' hA.nonempty := by simpa using card_le_card sub
    exact lt_of_not_ge fun a => no (a.trans b) ⟨A,hA,rfl⟩

theorem smoothed_suboctave_finiteness {C : ℕ → Cut} {L : ℕ → ℕ → ℝ}
    (h : Excision C L) (g : SmoothGain (gap C L)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply exceptional_finite_of_suboctave
  obtain ⟨B,c,cp,big⟩ := smooth_extract g
  obtain ⟨y,hy⟩ := eventually_atTop.mp (pareto_upper h B cp)
  filter_upwards [big,eventually_ge_atTop y] with X H hx
  obtain ⟨N,a,b,r⟩ := H
  exact ⟨N,a,b,Nat.pos_of_ne_zero fun z => r.not_ge (hy N (hx.trans a) z)⟩

end
end Erdos287PrimeTheory.Fusion
