import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The fourfold Heath–Brown identity for real-valued arithmetic functions -/

namespace Erdos287.Scheme8
open ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def truncatedMu (y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ y then (moebius : ArithmeticFunction ℝ) n else 0, by simp⟩

private theorem vanish_square (f : ArithmeticFunction ℝ) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, (n : ℝ) ≤ y → f n = 0) (n : ℕ) (hn : (n : ℝ) ≤ y^2) :
    (f^2) n = 0 := by
  rw [sq, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun ⟨a,b⟩ mem => ?_
  change f a * f b = 0
  have hab : a*b = n := (Nat.mem_divisorsAntidiagonal.mp mem).1
  by_cases ha : (a : ℝ) ≤ y
  · rw [h a ha,zero_mul]
  by_cases hb : (b : ℝ) ≤ y
  · rw [h b hb,mul_zero]
  have lt := (mul_le_mul_of_nonneg_right (lt_of_not_ge ha).le hy).trans_lt
    (mul_lt_mul_of_pos_left (lt_of_not_ge hb) (hy.trans_lt (lt_of_not_ge ha)))
  rw [← sq, ← Nat.cast_mul, hab] at lt
  exact (hn.not_gt lt).elim

/-- All four convolution factors in the residual product are supported above y. -/
theorem residual_vanish {y : ℝ} (hy : 0 ≤ y) (n : ℕ) (hn : (n : ℝ) ≤ y^4) :
    ((1 - truncatedMu y * (zeta : ArithmeticFunction ℝ))^4 * vonMangoldt :
      ArithmeticFunction ℝ) n = 0 := by
  let r : ArithmeticFunction ℝ := 1 - truncatedMu y * (zeta : ArithmeticFunction ℝ)
  have zero (k : ℕ) (hk : (k : ℝ) ≤ y) : r k = 0 := by
    have e : (truncatedMu y * (zeta : ArithmeticFunction ℝ)) k =
        ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) k := by
      rw [coe_mul_zeta_apply,coe_mul_zeta_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hd,hk0⟩ := Nat.mem_divisors.mp hi
      have le : (i : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
      exact if_pos (le.trans hk)
    rw [coe_moebius_mul_coe_zeta] at e
    change (1 : ArithmeticFunction ℝ) k - _ = 0
    exact sub_eq_zero.mpr e.symm
  have z2 := vanish_square r hy zero
  have z4 := vanish_square (r^2) (sq_nonneg y) z2
  change (r^4 * vonMangoldt : ArithmeticFunction ℝ) n = 0
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun ⟨a,b⟩ mem => ?_
  have ha : a ∈ n.divisors := by
    obtain ⟨eq,ne⟩ := Nat.mem_divisorsAntidiagonal.mp mem
    exact Nat.mem_divisors.mpr ⟨⟨b,eq.symm⟩, ne⟩
  obtain ⟨hd,hn0⟩ := Nat.mem_divisors.mp ha
  have le : (a : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
  have bound : (a : ℝ) ≤ (y^2)^2 := by rw [← pow_mul]; exact le.trans hn
  exact mul_eq_zero_of_left (z4 a bound) _

/-- Products on the right are Dirichlet convolutions. The factors 4 and 6
are ring numerals, hence scalar multiples of the convolution identity. -/
theorem heath_brown_four {y : ℝ} (hy : 0 ≤ y) (n : ℕ) (hn : (n : ℝ) ≤ y^4) :
    let u := truncatedMu y
    let z : ArithmeticFunction ℝ := zeta
    vonMangoldt n =
      ((4*u - 6*u^2*z + 4*u^3*z^2 - u^4*z^3) * ArithmeticFunction.log : ArithmeticFunction ℝ) n := by
  intro u z
  have log_eq : ArithmeticFunction.log = vonMangoldt * z := vonMangoldt_mul_zeta.symm
  have expansion :
      (4*u - 6*u^2*z + 4*u^3*z^2 - u^4*z^3) * ArithmeticFunction.log =
        vonMangoldt - (1-u*z)^4 * vonMangoldt := by
    rw [log_eq]
    ring
  rw [expansion]
  change vonMangoldt n = vonMangoldt n - ((1-u*z)^4 * vonMangoldt : ArithmeticFunction ℝ) n
  rw [show ((1-u*z)^4 * vonMangoldt : ArithmeticFunction ℝ) n = 0 from residual_vanish hy n hn,sub_zero]

end Erdos287.Scheme8
