import Erdos287PrimeTheory.Scheme19ActualCoprime
import Erdos287PrimeTheory.Scheme19ActualBV

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen
open scoped ArithmeticFunction.zeta

def clean (U D t m : ℕ) : ℝ :=
  if t ∣ m ∧ D.Coprime (m/t) then (short U (m/t):ℝ) else 0

def columnPrime (N U D t : ℕ) : ℝ := ∑ q ∈ band N, clean U D t (companion q)

def cols (U D : ℕ) := (Icc 1 U).filter fun a => a.Coprime (2*D)

theorem sieve_sign (D s : ℕ) (dp : 0 < D) :
    (∑ e ∈ D.divisors, if e ∣ s then (μ e:ℝ) else 0) =
      if D.Coprime s then 1 else 0 := by
  have f : D.divisors.filter (· ∣ s) = (D.gcd s).divisors := by
    ext e
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,dp.ne',(Nat.gcd_pos_of_pos_left s dp).ne']
  rw [←sum_filter,f,←Int.cast_sum,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  simp only [Nat.Coprime,apply_ite (Int.cast (R:=ℝ)), Int.cast_one,Int.cast_zero]

theorem clean_open (U D t m : ℕ) (dp : 0 < D) (mp : 0 < m) (odd : Odd m) :
    clean U D t m = ∑ e ∈ D.divisors, (μ e:ℝ) *
      ∑ a ∈ cols U D, if (t*e)*a ∣ m then (μ a:ℝ) else 0 := by
  by_cases tdm : t ∣ m
  · have ex (e : ℕ) (he : e ∈ D.divisors) (a : ℕ) (ha : a ∈ cols U D) :
        (t*e)*a ∣ m ↔ e ∣ m/t ∧ a ∣ m/t := by
      have co := ((Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).2.symm).of_dvd_left
        (Nat.mem_divisors.mp he).1
      rw [mul_assoc, ←Nat.dvd_div_iff_mul_dvd tdm]
      exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have z : (∑ e ∈ D.divisors, (μ e:ℝ) *
          ∑ a ∈ cols U D, if (t*e)*a ∣ m then (μ a:ℝ) else 0) =
        (∑ e ∈ D.divisors, if e ∣ m/t then (μ e:ℝ) else 0) *
          ∑ a ∈ cols U D, if a ∣ m/t then (μ a:ℝ) else 0 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro e he
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro a ha
      simp only [ex e he a ha]
      by_cases l : e ∣ m/t <;> simp [l]
    rw [z,sieve_sign D _ dp,clean]
    by_cases co : D.Coprime (m/t)
    · rw [if_pos co,one_mul,if_pos ⟨tdm,co⟩]
      have z := layer_expand U t mp
      rw [layer,if_pos tdm] at z
      rw [z,cols,sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases dv : a ∣ m/t
      · have am := dv.trans (Nat.div_dvd_of_dvd tdm)
        have h := Nat.coprime_mul_iff_right.mpr
          ⟨(Nat.coprime_two_right.mpr odd).of_dvd_left am,co.symm.of_dvd_left dv⟩
        rw [if_pos ((Nat.dvd_div_iff_mul_dvd tdm).mp dv),if_pos h,if_pos dv]
      simp [←Nat.dvd_div_iff_mul_dvd tdm,dv]
    simp [co]
  rw [clean,if_neg (fun a => tdm a.1)]
  symm
  refine sum_eq_zero fun e _ => mul_eq_zero_of_right _ ?_
  exact sum_eq_zero fun a _ => if_neg (fun h => tdm
    ((dvd_mul_right t e).trans ((dvd_mul_right _ _).trans h)))

theorem columnPrime_open (N U D t : ℕ) (dp : 0 < D) :
    columnPrime N U D t = ∑ e ∈ D.divisors, (μ e:ℝ) *
      ∑ a ∈ cols U D, (μ a:ℝ)*(hits N (t*e*a)).card := by
  unfold columnPrime
  have z (q : ℕ) (hq : q ∈ band N) := clean_open U D t (companion q) dp
    (by have p := (mem_filter.mp hq).2.pos;unfold companion;omega)
    (by have p := (mem_filter.mp hq).2.pos;exact ⟨q-1,by unfold companion;omega⟩)
  rw [sum_congr rfl z,sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem columnPrime_even {N U D t : ℕ} (h : ¬Odd t) : columnPrime N U D t = 0 := by
  apply sum_eq_zero
  intro q hq
  apply if_neg
  intro u
  have p := (mem_filter.mp hq).2.pos
  have odd : Odd (companion q) := ⟨q-1,by unfold companion;omega⟩
  exact h (Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr odd).of_dvd_left u.1))

end
end Erdos287PrimeTheory.Scheme19Actual
