import Erdos287PrimeTheory.Scheme19ActualAggregate

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen

/-- Coefficients for the remaining short divisor, with the outer coprimality retained. -/
def rowWeight (w : ℕ → ℝ) (use : ℕ → ℕ → Prop) (D r : ℕ) : ℝ :=
  if use D r ∧ D.Coprime r then -(w D * (μ D:ℝ) * (μ r:ℝ)) else 0

def selectedShort (U : ℕ) (use : ℕ → ℕ → Prop) (D k : ℕ) : ℤ :=
  ∑ r ∈ k.divisors, if use D r then -(μ r) * short U (k/r) else 0

def narrow (N : ℕ) (w : ℕ → ℝ) (use : ℕ → ℕ → Prop) :=
  ∀ D r : ℕ, 0 < D → 0 < r → w D ≠ 0 → use D r → ((D*r:ℕ):ℝ) ≤ far N

def divisorWeights (N K : ℕ) (w : ℕ → ℝ) :=
  ∀ D ∈ Icc 1 N, |w D| ≤ tau D^K

theorem rowWeight_light {N K : ℕ} {w : ℕ → ℝ} {use : ℕ → ℕ → Prop}
    (n : narrow N w use) (g : divisorWeights N K w) :
    Light N K (rowWeight w use) := by
  intro D hD r hr ne
  unfold rowWeight at *
  split at ne
  next p =>
    rw [if_pos p]
    have nz : w D ≠ 0 := fun eq => ne (by simp [eq])
    refine ⟨n D r (mem_Icc.mp hD).1 (mem_Icc.mp hr).1 nz p.1,?_⟩
    rw [abs_neg,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (mu_bound r)).trans
      ((mul_le_of_le_one_right (by positivity) (mu_bound D)).trans (g D hD))
  exact (ne rfl).elim

variable {m N D r : ℕ}

theorem row_inner_eq (U : ℕ) (w : ℕ → ℝ) (use : ℕ → ℕ → Prop)
    (hm : 0 < m) (mn : m ≤ 2*N) :
    (if D ∣ m then (if D.Coprime (m/D) then
        w D * (μ D:ℝ) * selectedShort U use D (m/D) else 0) else 0) =
      ∑ r ∈ Icc 1 (2*N), rowWeight w use D r * clean U D (D*r) m := by
  by_cases h : D ∣ m
  · have kp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h) hm
    rw [if_pos h,selectedShort,divisors_cut _ kp ((Nat.div_le_self _ _).trans mn),
      Int.cast_sum,mul_sum,ite_sum_zero]
    apply sum_congr rfl
    intro r hr
    by_cases dv : r ∣ m/D
    · have co : D.Coprime (m/D) ↔ D.Coprime r ∧ D.Coprime (m/(D*r)) := by
        conv_lhs => rw [←Nat.mul_div_cancel' dv]
        rw [Nat.coprime_mul_iff_right,Nat.div_div_eq_div_mul]
      have v := (Nat.dvd_div_iff_mul_dvd h).mp dv
      rw [if_pos dv,Nat.div_div_eq_div_mul]
      unfold rowWeight clean
      split_ifs <;> grind [Int.cast_mul,Int.cast_neg,Int.cast_zero]
    have z : ¬D*r ∣ m := fun w => dv ((Nat.dvd_div_iff_mul_dvd h).mpr w)
    simp [dv,clean,z]
  rw [if_neg h]
  symm
  apply sum_eq_zero
  intro r _
  have z : ¬D*r ∣ m := fun d => h ((dvd_mul_right _ _).trans d)
  simp [clean,z]

theorem weighted_divisors (U : ℕ) (w : ℕ → ℝ) (use : ℕ → ℕ → Prop)
    (hm : 0 < m) (mn : m ≤ 2*N) :
    applyRow w (selectedShort U use) m =
      ∑ D ∈ Icc 1 (2*N), ∑ r ∈ Icc 1 (2*N), rowWeight w use D r * clean U D (D*r) m := by
  rw [applyRow,divisors_cut _ hm mn]
  apply sum_congr rfl
  intro D _
  exact row_inner_eq U w use hm mn

theorem weighted_to_strip (U : ℕ) {w : ℕ → ℝ} {use : ℕ → ℕ → Prop}
    (np : 1 ≤ N) (n : narrow N w use) :
    ∑ q ∈ band N, applyRow w (selectedShort U use) (companion q) =
      stripSum N U (rowWeight w use) := by
  have adj (q : ℕ) (hq : q ∈ band N) :=
    weighted_divisors U w use
      (show 0 < companion q by have := (mem_filter.mp hq).2.pos;unfold companion; omega)
      (show companion q ≤ 2*N by have := (mem_Ioc.mp (mem_filter.mp hq).1).2;unfold companion;omega)
  rw [sum_congr rfl adj,sum_comm]
  have sub : Icc 1 N ⊆ Icc 1 (2*N) := Icc_subset_Icc_right (by omega)
  have z (D r : ℕ) (hd : D ∈ Icc 1 (2*N)) (hr : r ∈ Icc 1 (2*N))
      (l : N < D*r) : rowWeight w use D r = 0 := by
    unfold rowWeight; split
    next p =>
      by_cases b : w D = 0
      · simp [b]
      exact (l.not_ge (far_below np (n D r (mem_Icc.mp hd).1 (mem_Icc.mp hr).1 b p.1))).elim
    rfl
  unfold stripSum
  rw [←sum_subset sub (f:=fun D => ∑ q ∈ band N, ∑ r ∈ Icc 1 (2*N),
      rowWeight w use D r * clean U D (D*r) (companion q))]
  · apply sum_congr rfl
    intro D hd
    rw [sum_comm]
    rw [←sum_subset sub (f:=fun r => ∑ q ∈ band N,
      rowWeight w use D r * clean U D (D*r) (companion q))]
    · simp only [columnPrime,mul_sum]
    intro r hr nt
    have h : N < r := lt_of_not_ge (fun h => nt (mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h⟩))
    simp only [z _ _ (sub hd) hr (h.trans_le (Nat.le_mul_of_pos_left _ (mem_Icc.mp hd).1)),
      zero_mul,sum_const_zero]
  intro D hd nt
  have h : N < D := lt_of_not_ge (fun h => nt (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,h⟩))
  apply sum_eq_zero
  intro q _
  apply sum_eq_zero
  intro r hr
  rw [z _ _ hd hr (h.trans_le (Nat.le_mul_of_pos_right _ (mem_Icc.mp hr).1)),zero_mul]

end
end Erdos287PrimeTheory.Scheme19Actual
