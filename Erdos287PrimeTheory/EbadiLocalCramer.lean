import Erdos287PrimeTheory.EbadiLocalVariance
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

/-- Take D to be the product of the small primes in a Cramér model. -/
def cramer (D m : ℕ) : ℝ :=
  if Nat.Coprime D m then (D:ℝ) / D.totient else 0

/-- The prime-only von Mangoldt weight excludes all higher powers. -/
def primeLog (m : ℕ) : ℝ := if Nat.Prime m then log m else 0

theorem primeLog_total {N H h : ℕ} (hp : 0 < H) (hs : h ≤ H) :
    total N H primeLog h ≤ log (2*N) * (pairCount N h:ℝ) := by
  rw [←prime_total hp hs,total_eq hp hs,total_eq hp hs,corr,corr,mul_sum]
  apply sum_le_sum
  intro q _
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  split
  · by_cases p : Nat.Prime m
    · simp only [primeLog,primeWt,if_pos p,mul_one]
      have mp := p.pos
      exact log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp hm).2)
    · simp [primeLog,primeWt,p]
  · simp

/-- The same D must serve both estimates. The error budget is a localized
Fourier condition on the difference of the model and the prime-only weight.
Neither estimate assumes the existence of shifted prime pairs. -/
structure CramerData (N H : ℕ) (A : ℝ) where
  D : ℕ
  dp : 0 < D
  n₂ : 2 ≤ N
  hp : 0 < H
  hN : H ≤ N
  δ : ℝ
  positive : 0 < δ
  model_lower : ∀ h ∈ Icc 1 H, Odd h →
    log (2*N)*target N + δ ≤ total N H (cramer D) h
  budget : (blocks N H).card * (∑ j ∈ blocks N H,
      peak (S N H j) (cramer D - primeLog)^2 * (Q N H j).card)
      ≤ H/(log N)^A * δ^2

theorem pairs_of_cramer {N H : ℕ} {A : ℝ} (s : CramerData N H A) : Pairs N H A := by
  let E := bad N H
  let w := cramer s.D - primeLog
  have p := s.positive
  have g : 0 ≤ log (2*N) := log_nonneg (by
    have a := s.n₂
    exact_mod_cast (show 1 ≤ 2*N by omega))
  have l : ∀ h ∈ E, s.δ^2 ≤ total N H w h ^2 := by
    intro h hh
    obtain ⟨i,o,t⟩ := mem_filter.mp hh
    have a := s.model_lower h i o
    have b := primeLog_total (N:=N) s.hp (mem_Icc.mp i).2
    apply pow_le_pow_left₀ p.le
    unfold w
    rw [total_sub]
    linarith only [a,b,mul_le_mul_of_nonneg_left t.le g]
  have b := localized_bessel_bound E (blocks N H) (Q N H) (S N H) w
    (fun j => peak (S N H j) w) (fun j _ => peak_bound _ _)
  apply pairs_of_bad
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ = ∑ _h ∈ E, s.δ^2 := by simp [E]
    _ ≤ ∑ h ∈ E, total N H w h ^2 := sum_le_sum l
    _ ≤ _ := b.trans s.budget

def cutoff (N : ℕ) : ℝ := exp ((log N)^(1/10 : ℝ))

def smallPrimes (N : ℕ) := (range ⌈cutoff N⌉₊).filter Nat.Prime

def smallProduct (N : ℕ) := ∏ p ∈ smallPrimes N, p

theorem smallPrimes_iff (N p : ℕ) : p ∈ smallPrimes N ↔ Nat.Prime p ∧ (p:ℝ) < cutoff N := by
  rw [smallPrimes,mem_filter,mem_range,Nat.lt_ceil,and_comm]

theorem smallProduct_pos (N : ℕ) : 0 < smallProduct N :=
  Finset.prod_pos (fun p hp => ((smallPrimes_iff N p).mp hp).1.pos)

def CramerInputs (φ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → φ+ε < 1 → ∀ A : ℝ, 0 < A →
    ∀ᶠ N : ℕ in atTop, ∃ s : CramerData N (length N (φ+ε)) A, s.D = smallProduct N

theorem supply_of_cramer {φ : ℝ} (u : CramerInputs φ) :
    ShortShiftPrimePairSupply φ := by
  intro ε ep b A ap
  filter_upwards [u ε ep b A ap] with N s
  exact pairs_of_cramer s.choose

theorem third_of_cramer (u : CramerInputs (1/3)) : ShortShiftPrimePairSupply (1/3) :=
  supply_of_cramer u

end
end Erdos287PrimeTheory.EbadiLocal

