import Erdos287GapTheory.Combinatorics.MultiplierExclusion

namespace Erdos287GapTheory
open Finset

def Exceptional (k M : ℕ) : Prop :=
  ∃ (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧ 1 < s ⟨0, by omega⟩ ∧
    (∑ i, 1 / (s i : ℚ)) = 1 ∧ s ⟨k-1, by omega⟩ = M ∧ max_gap k s ≤ 2

def ExceptionalMaxima : Set ℕ := {M | ∃ k, Exceptional k M}
def ExceptionalLengths : Set ℕ := {k | ∃ M, Exceptional k M}
def FiniteReduction : Prop := ∃ N : ℕ, ∀ M ≥ N, M ∉ ExceptionalMaxima

theorem exceptional_length_le_max {k M : ℕ} (h : Exceptional k M) : k ≤ M := by
  obtain ⟨hk,s,hs,hfirst,_,hlast,_⟩ := h
  have sub : denominators s ⊆ Icc 1 M := by
    intro n hn
    have hh := denominators_bounds (by omega) hs hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := card_le_card sub
  simpa [denominators, card_image_of_injective _ hs.injective, Nat.card_Icc] using hc

/-- An arithmetic covering hypothesis whose conclusion refers to a prescribed M. -/
def AdjacentCoverAt (M : ℕ) : Prop :=
  ∃ C m p q a b : ℕ, p.Prime ∧ q.Prime ∧
    max (M/(C+1)) (B C) < min p q ∧
    (M : ℝ)/Real.exp 1 + 1 ≤ m ∧ m+1 ≤ M ∧ m=a*p ∧ m+1=b*q

theorem exclude_of_cover {M : ℕ} (h : AdjacentCoverAt M) : M ∉ ExceptionalMaxima := by
  rintro ⟨k,hk,s,hs,hf,h1,rfl,hgap⟩
  obtain ⟨C,m,p,q,a,b,hp,hq,hpq,hm,hM,ha,hb⟩ := h
  have := adjacent_excluded_multiples hk s hs hf h1 hp hq hpq hm hM ha hb
  omega

theorem finite_reduction_of_eventual_cover {N : ℕ} (h : ∀ M ≥ N, AdjacentCoverAt M) :
    FiniteReduction := ⟨N, fun M hM => exclude_of_cover (h M hM)⟩

/-- All sufficiently large prime multiples of each fixed cofactor are excluded
as maximal denominators, without an adjacent-pair supply hypothesis. -/
theorem prime_multiple_max_excluded {a p : ℕ} (hp : p.Prime) (hB : B a < p) :
    a*p ∉ ExceptionalMaxima := by
  rintro ⟨k,hk,s,hs,hf,h1,hlast,_⟩
  have hS (n : ℕ) (hn : n ∈ denominators s) : 0 < n ∧ n ≤ a*p := by
    have hh := denominators_bounds (by omega) hs hn
    exact ⟨by omega, by omega⟩
  have hsum := (sum_denominators_reciprocals_rat hs).trans h1
  have hz := forbiddenPrime hp hS hsum (by simpa [Nat.mul_div_cancel _ hp.pos] using hB)
  exact hz _ (mem_denominators.mpr ⟨_,hlast⟩) (dvd_mul_left _ _)

/-- A prime-pair supply on the particular target scale, with cofactor cap C. -/
def PairSupply (C M : ℕ) : Prop :=
  ∃ m p q a b : ℕ, 1 ≤ a ∧ a ≤ C ∧ 1 ≤ b ∧ b ≤ C ∧
    p.Prime ∧ q.Prime ∧ M/(C+1) < min p q ∧
    (M : ℝ)/Real.exp 1 + 1 ≤ m ∧ m+1 ≤ M ∧ m=a*p ∧ m+1=b*q

theorem reduction_with_threshold {N C : ℕ} (h : ∀ M ≥ N, PairSupply C M) :
    ∀ M ≥ max N ((C+1)*B C), M ∉ ExceptionalMaxima := by
  intro M hM
  obtain ⟨m,p,q,a,b,_,_,_,_,hp,hq,hmin,hm,hu,ha,hb⟩ :=
    h M ((le_max_left _ _).trans hM)
  have hBC : B C ≤ M/(C+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos C)).mpr
    (by simpa [Nat.mul_comm] using (le_max_right N ((C+1)*B C)).trans hM)
  exact exclude_of_cover ⟨C,m,p,q,a,b,hp,hq,by simpa [max_eq_left hBC] using hmin,hm,hu,ha,hb⟩

theorem adjacent_form_identity (u h n : ℕ) :
    (u+1)*(h*u*n+1) = u*(h*(u+1)*n+1)+1 := by ring

/-- Four reciprocal slopes cannot all have their pairwise distances in an
interval [lo,hi] of ratio less than three. The ordered extreme and adjacent
distances already contradict these bounds. -/
theorem four_slope_obstruction {x₁ x₂ x₃ x₄ lo hi : ℝ}
    (h₁ : lo ≤ x₂-x₁) (h₂ : lo ≤ x₃-x₂) (h₃ : lo ≤ x₄-x₃)
    (h₄ : x₄-x₁ ≤ hi) (hspan : hi < 3*lo) : False := by linarith

/-- Entry point for a published tail theorem stated for finite sequences
and real reciprocal sums. The bound N is preserved. -/
theorem tail_of_sequence_gap {N : ℕ}
    (h : ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ → (∑ i, 1 / (s i : ℝ)) = 1 →
      N ≤ s ⟨k-1, by omega⟩ → 3 ≤ max_gap k s) :
    ∀ M ≥ N, M ∉ ExceptionalMaxima := by
  rintro M hM ⟨k,hk,s,hs,hf,h1,rfl,hgap⟩
  have := h k hk s hs hf ((sum_reciprocals_rat_iff_real s).mp h1) hM
  omega


end Erdos287GapTheory
