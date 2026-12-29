import Erdos287PrimeTheory.DirectionOne.Assembly
import Erdos287PrimeTheory.QuantitativeDuality
import Erdos287PrimeTheory.ShiftedWindow
import Erdos287PrimeTheory.DyadicSubsequence

/-! A comparison of the three prime-window tests. The constants in the
finite tests are on the scale of ONE prime pair. No positive density
assumption is implicit in these equivalences. -/

namespace Erdos287PrimeTheory.Frontier
open Filter Finset Erdos287Certificate Erdos287PrimeTheory.Chen ShiftedPairVariance
open Erdos287Medium Erdos287MediumDistribution Erdos287ShortArithmetic
open Erdos287SquareDivisors Erdos287MajorArcs
open scoped Classical
noncomputable section

def roughTwo (N : ℕ) := (roughPrimes N).filter fun q => almost (companion q)
def semis (N : ℕ) := (roughTwo N).filter fun q => ¬(2*q-1).Prime

theorem window_iff_pairs (N : ℕ) : Window N ↔ 0 < (primePairSet N).card := by
  rw [window_iff,card_pos]
  constructor
  · rintro ⟨q,hq,lo,hi⟩
    exact ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,lo⟩,hq⟩⟩
  · rintro ⟨q,hq⟩
    obtain ⟨hi,h⟩ := mem_filter.mp hq
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    exact ⟨q,h,r,by omega⟩

theorem prime_part (N : ℕ) :
    (roughTwo N).filter (fun q => (2*q-1).Prime) = primePairSet N := by
  ext q
  simp only [roughTwo,roughPrimes,primePairSet,companion,mem_filter]
  constructor
  · rintro ⟨⟨⟨⟨h,hp⟩,_⟩,_⟩,hq⟩
    exact ⟨h,hp,hq⟩
  · rintro ⟨h,hp,hq⟩
    have hl := (mem_Ioc.mp h).1
    have h2 := hq.two_le
    have bound : 2*N ≤ (2*q-1)^10 := calc
      _ ≤ 2*(2*q-1) := by omega
      _ ≤ (2*q-1)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    refine ⟨⟨⟨⟨h,hp⟩,?_⟩,?_⟩,hq⟩ <;> simp [almost,Nat.primeFactorsList_prime hq,bound]

/-- Counts include possible prime squares in the composite term. -/
theorem chen_partition (N : ℕ) :
    (primePairSet N).card + (semis N).card = goodCount N := by
  rw [← prime_part]
  exact card_filter_add_card_filter_not (s := roughTwo N) (p := fun q => (2*q-1).Prime)

theorem window_iff_composites (N : ℕ) :
    Window N ↔ (semis N).card < goodCount N := by
  rw [window_iff_pairs,← chen_partition]
  omega

/-- A specific obstruction even at the stronger 3/11 cutoff. -/
theorem missing_window_74 :
    43 ∈ roughTwo 74 ∧ 43 ∈ strongBlock 74 ∧ 148^3 < (5:ℕ)^11 ∧
    2*(43:ℕ)-1 = 5*17 ∧ ¬Window 74 := by
  have hh : ¬Window 74 := by rw [finite_classification 74 (by decide) (by norm_num)]; decide
  have factors : (2*43-1:ℕ).primeFactorsList = [5,17] := by
    change (83+2:ℕ).primeFactorsList = _
    rw [Nat.primeFactorsList_add_two,show (83+2:ℕ).minFac = 5 by norm_num,
      show (83+2:ℕ)/5 = 17 by decide,Nat.primeFactorsList_prime (by decide : Nat.Prime 17)]
  refine ⟨?_,?_,by decide,by decide,hh⟩
  · simp only [roughTwo,roughPrimes,mem_filter,mem_Ioc,almost,companion,factors]
    decide
  · rw [strongBlock,mem_filter,mem_Ioc]
    unfold strongGood
    rw [factors,show (2*43-1:ℕ).minFac = 5 by norm_num]
    decide

/-- The unweighted Chen bound is sufficient if the remaining semiprimes
are fewer than the very same lower bound. -/
theorem prime_conjecture_of_composite_bound {c : ℝ}
    (hc : ∀ᶠ N : ℕ in atTop, c*N/(Real.log N)^2 ≤ (goodCount N : ℝ))
    (hs : ∀ᶠ N : ℕ in atTop, ((semis N).card : ℝ) < c*N/(Real.log N)^2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2*N ∧ Nat.Prime ((p+1)/2) := by
  apply eventually_atTop.mp
  filter_upwards [hc,hs] with N h1 h2
  apply (window_iff_composites N).mpr
  exact_mod_cast h2.trans_le h1

theorem window_iff_weight {N : ℕ} (hn : 2 ≤ N) :
    Window N ↔ (Real.log N)^2/2 ≤ primePairWeight N := by
  rw [window_iff_pairs]
  obtain ⟨hlo,hhi⟩ := pair_weight_sandwich N hn
  constructor
  · intro h
    have one : (1:ℝ) ≤ (primePairSet N).card := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right one (sq_nonneg (Real.log N))]
  · intro h
    by_contra! e
    have z : (primePairSet N).card = 0 := by omega
    rw [z,Nat.cast_zero, mul_zero,zero_mul] at hhi
    have hp := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1<N by omega))
    linarith [sq_pos_of_pos hp]

theorem shifted_minus_one (N : ℕ) : W_shift N (-1) = primePairWeight N := by
  unfold W_shift highPrimes lowPrimes primePairWeight
  refine sum_congr rfl fun p hp => ?_
  have hpN := (mem_Icc.mp (mem_filter.mp hp).1).1
  have ss : (Ioc (N/2) N).filter Nat.Prime ⊆ (Icc 1 N).filter Nat.Prime := by
    intro q h
    obtain ⟨hq,hprime⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le,(mem_Ioc.mp hq).2⟩,hprime⟩
  refine Eq.trans ?_ (sum_subset ss ?_)
  · refine sum_congr rfl fun q _ => ?_
    have he : (p : ℤ) - 2*q = -1 ↔ p+1 = 2*q := by omega
    simp only [he]
  · intro q hq hnq
    have h := mem_filter.mp hq
    apply if_neg
    intro he
    exact hnq (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(mem_Icc.mp h.1).2⟩,h.2⟩)

/-- At a single shift this is a one-sided condition, not an L² norm. -/
theorem window_iff_minor_deficit {N : ℕ} (hn : 2 ≤ N) (B : ℕ) :
    let main := (MajorArcMainTerm N (majorArcs N B) (-1)).re
    Window N ↔ main - W_shift N (-1) ≤ main - (Real.log N)^2/2 := by
  dsimp only
  rw [shifted_minus_one,window_iff_weight hn,sub_le_sub_iff_left]

theorem window_iff_finite_twist {N : ℕ} (hn : 2 ≤ N) :
    Window N ↔ TwistedShortDivisorSum N (2*(N:ℝ)^(11/20:ℝ)) + (Real.log N)^2/2 ≤
      below N ((N:ℝ)^(9/20:ℝ)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have eq := primePairWeight_add_twist N (y := (N:ℝ)^(9/20:ℝ)) (K := 2*(N:ℝ)^(11/20:ℝ))
    (by positivity) (by positivity)
    (by rw [mul_assoc,← Real.rpow_add np]; norm_num)
  rw [window_iff_weight hn, ← eq,add_comm (TwistedShortDivisorSum _ _),add_le_add_iff_right]

/-- The conjecture only asks for one pair. This criterion does not
require a fixed saving in the limiting density or a level above 1/2. -/
theorem prime_conjecture_iff_finite_twist :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2*N ∧ Nat.Prime ((p+1)/2)) ↔
    (∀ᶠ N : ℕ in atTop, TwistedShortDivisorSum N (2*(N:ℝ)^(11/20:ℝ)) +
      (Real.log N)^2/2 ≤ below N ((N:ℝ)^(9/20:ℝ))) := by
  change (∃ N₀ : ℕ, ∀ N ≥ N₀, Window N) ↔ _
  rw [← eventually_atTop]
  exact eventually_congr (by filter_upwards [eventually_ge_atTop (2:ℕ)] with N hn
                             exact window_iff_finite_twist hn)

end
end Erdos287PrimeTheory.Frontier
