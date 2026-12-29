import Erdos287PrimeTheory.EbadiLocalFourier
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

/-- A half-open partition, including a truncated final block. -/
def label (N H q : ℕ) := (q-N/2-1)/H
def blocks (N H : ℕ) := range ((N-N/2+H-1)/H)
def base (N H j : ℕ) := N/2+j*H
def Q (N H j : ℕ) := (lowPrimes N).filter (fun q => label N H q = j)
def S (N H j : ℕ) := (Icc N (2*N)).filter
  (fun m => 2*base N H j < m ∧ m ≤ 2*base N H j+3*H)
def total (N H : ℕ) (w : ℕ → ℝ) (h : ℕ) := ∑ j ∈ blocks N H, corr (Q N H j) (S N H j) w h
def primeWt (m : ℕ) : ℝ := if Nat.Prime m then 1 else 0

theorem label_mem {N H q : ℕ} (hp : 0 < H) (hq : q ∈ lowPrimes N) :
    label N H q ∈ blocks N H := by
  have b := mem_Ioc.mp (mem_filter.mp hq).1
  rw [blocks,mem_range,label,show N-N/2+H-1=N-N/2-1+H by omega,Nat.add_div_right _ hp]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem block_mem {N H q j : ℕ} (hp : 0 < H) (hq : q ∈ Q N H j) :
    base N H j < q ∧ q ≤ base N H j+H := by
  obtain ⟨h₁,e⟩ := mem_filter.mp hq
  subst j
  have b := mem_Ioc.mp (mem_filter.mp h₁).1
  unfold base label
  have a := Nat.div_mul_le_self (q-N/2-1) H
  have c := Nat.lt_div_mul_add (a:=q-N/2-1) hp
  omega

theorem total_eq {N H h : ℕ} (hp : 0 < H) (hs : h ≤ H) (w : ℕ → ℝ) :
    total N H w h = corr (lowPrimes N) (Icc N (2*N)) w h := by
  unfold total corr
  conv => rhs; rw [←sum_fiberwise_of_maps_to (fun q hq => label_mem (N:=N) (q:=q) hp hq)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro q hq
  have b := block_mem (N:=N) (q:=q) (j:=j) hp hq
  rw [S,sum_filter]
  apply sum_congr rfl
  intro m _
  split
  · rfl
  · rw [if_neg (by omega)]

theorem prime_total {N H h : ℕ} (hp : 0 < H) (hs : h ≤ H) :
    total N H primeWt h = (pairCount N h : ℝ) := by
  rw [total_eq hp hs,corr,pairCount,←sum_boole,sum_product]
  conv => rhs;rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [highPrimes,sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases b : Nat.Prime m <;> simp [primeWt,b]

theorem total_sub (N H h : ℕ) (u v : ℕ → ℝ) :
    total N H (u-v) h = total N H u h - total N H v h := by
  simp only [total,corr,Pi.sub_apply,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp

theorem total_domination {N H h : ℕ} (hp : 0 < H) (hs : h ≤ H) (u : ℕ → ℝ)
    (z : ∀ m ∈ Icc N (2*N), u m ≤ 2*primeWt m) :
    total N H u h ≤ 2*(pairCount N h : ℝ) := by
  rw [←prime_total hp hs,total_eq hp hs,total_eq hp hs,corr,corr,mul_sum]
  apply sum_le_sum
  intro q _
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  split
  · exact z m hm
  · simp

end
end Erdos287PrimeTheory.EbadiLocal

