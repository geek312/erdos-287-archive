import Erdos287PrimeTheory.EbadiLocalArcs
import Erdos287PrimeTheory.EbadiLocalMobius
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def target (N : ℕ) := ErdosSeriesLimit.twinPrimeConstant / 32 * N / (log N)^2

def bad (N H : ℕ) :=
  (Icc 1 H).filter fun h : ℕ => Odd h ∧ (pairCount N h:ℝ) < target N

theorem pairs_of_bad {N H : ℕ} {A : ℝ} (b : ((bad N H).card:ℝ) ≤ H/(log N)^A) :
    Pairs N H A := by
  refine ⟨bad N H,filter_subset _ _,b,?_⟩
  intro h hh o z
  exact not_lt.mp fun p => z (mem_filter.mpr ⟨hh,o,p⟩)

/-- Finite, separated analytic inputs. The main term is an actual major-arc
coefficient, and only an aggregate L² budget for the twisted peaks is needed.
The signed loss absorbs the upper sieve for triple factors and square errors. -/
structure SieveData (N H : ℕ) (A : ℝ) where
  D : ℕ
  R : ℝ
  c : ℕ → ℝ
  loss : ℕ → ℝ
  δ : ℝ
  positive : 0 < δ
  n₂ : 2 ≤ N
  hp : 0 < H
  hN : H ≤ N
  dp : 1 ≤ D
  rp : 1 ≤ R
  dR : (D:ℝ) ≤ H/R
  hw : ∀ d ∈ Icc 1 D, |c d| ≤ 1
  pointwise : ∀ m ∈ Icc N (2*N),
    (divisorWeight D c - divisorWeight D c * mu - loss) m ≤ 2*primeWt m
  major_lower : ∀ h ∈ Icc 1 H, Odd h →
    2*target N + 2*δ + total N H loss h ≤ majorTotal N H R (divisorWeight D c) h
  budget : (blocks N H).card * (∑ j ∈ blocks N H,
      ((288*((H:ℝ)/R)*log N)^2 + peak (S N H j) (divisorWeight D c * mu)^2) * (Q N H j).card)
      ≤ H/(log N)^A * (2*δ^2)

theorem pairs_of_sieve {N H : ℕ} {A : ℝ} (s : SieveData N H A) : Pairs N H A := by
  let v := divisorWeight s.D s.c
  let E := bad N H
  let x := fun h => total N H v h - majorTotal N H s.R v h
  let y := total N H (v*mu)
  have l : ∀ h ∈ E, 2*s.δ^2 ≤ x h ^2 + y h ^2 := by
    intro h hh
    obtain ⟨i,o,t⟩ := mem_filter.mp hh
    have a := s.major_lower h i o
    have b := total_domination s.hp (mem_Icc.mp i).2 (v-v*mu-s.loss) s.pointwise
    rw [total_sub,total_sub] at b
    have q : 2*s.δ ≤ -x h + y h := by
      unfold x y v
      unfold v at b
      linarith only [a,b,t]
    have dp := s.positive
    nlinarith only [pow_le_pow_left₀ (by positivity) q 2,sq_nonneg (x h + y h)]
  have a := local_remainder s.dp s.rp s.dR s.hN s.n₂ s.c s.hw E
  have b := localized_bessel_bound E (blocks N H) (Q N H) (S N H) (v*mu)
    (fun j => peak (S N H j) (v*mu)) (fun j _ => peak_bound _ _)
  apply pairs_of_bad
  apply le_of_mul_le_mul_right _ (show 0 < 2*s.δ^2 by have := s.positive; positivity)
  calc
    _ = ∑ _h ∈ E, 2*s.δ^2 := by simp [E]
    _ ≤ ∑ h ∈ E, (x h^2 + y h^2) := sum_le_sum l
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add a b).trans ?_
      have u := s.budget
      simp only [add_mul,sum_add_distrib,mul_add] at u
      exact u

/-- Asymptotic interface. No estimate about the number of prime pairs is an input. -/
def LocalizedInputs (φ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → φ+ε < 1 → ∀ A : ℝ, 0 < A →
    ∀ᶠ N : ℕ in atTop, Nonempty (SieveData N (length N (φ+ε)) A)

theorem supply_of_localized {φ : ℝ} (u : LocalizedInputs φ) :
    ShortShiftPrimePairSupply φ := by
  intro ε ep b A ap
  filter_upwards [u ε ep b A ap] with N s
  exact pairs_of_sieve s.some

end
end Erdos287PrimeTheory.EbadiLocal

