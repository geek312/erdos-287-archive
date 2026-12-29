import Erdos287PrimeTheory.Scheme17CoprimeSplit
import Erdos287.Scheme15Divisor

/-! Uniform short coprime sums at every fixed power scale. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000

namespace CoprimeLocal

private theorem short_cost {x z r : ℝ} (B : ℕ) (hx : 1 ≤ x) (hz : z ≤ x)
    (rp : 0 < r) (high : 4/r^(B+2) ≤ x) :
    (1+z)/(r*x)^(B+2) * x^B ≤ 1/2 := by
  have xp := zero_lt_one.trans_le hx
  have a := (div_le_iff₀ (pow_pos rp _)).mp high
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_pow,
    pow_add x B 2]
  have l := mul_le_mul_of_nonneg_right (show 2*(1+z) ≤ 4*x by linarith)
    (pow_nonneg xp.le B)
  have u := mul_le_mul_of_nonneg_right a (show 0 ≤ x*x^B by positivity)
  linarith only [l,u]

private theorem tail_cost {x z C R : ℝ} (B : ℕ) (hx : 1 ≤ x) (hz : z ≤ x)
    (zn : 0 ≤ z) (rp : 0 < R) (cp : 0 ≤ C) (cl : C ≤ 2*R)
    (high : 32*x^(B+3) ≤ R) :
    (1+z)^3*C/R^2 * x^B ≤ 1/2 := by
  have xp := zero_lt_one.trans_le hx
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ 1+z) (show 1+z ≤ 2*x by linarith) 3
  have l := mul_le_mul_of_nonneg_right (mul_le_mul a cl cp (by positivity))
    (pow_nonneg xp.le B)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [pow_add] at high
  linarith only [l,mul_le_mul_of_nonneg_right high rp.le]

theorem transfer (h : SummatoryMobiusPolylog) {r : ℝ} (rp : 0 < r) (ru : 4*r ≤ 1) :
    MovingCoprime (fun N => ⌊(N:ℝ)^(4*r)⌋₊) := by
  intro B
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (muOver_small h (B+2))
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have l := tendsto_log_atTop.comp t
  have s := (tendsto_rpow_atTop rp).comp t
  have rr : 0 < r/2 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),l.eventually_ge_atTop 1,
    l.eventually_ge_atTop (4/r^(B+2)),s.eventually_ge_atTop 2,s.eventually_ge_atTop J,
    t.eventually (Erdos287.Scheme15Band.log_powers_small (B+3) 32 (r/2) (by norm_num) rr),
    Erdos287.Scheme15Pool.divisor_bound rr] with N np lg hi ge large fee div t ht
  change 1 ≤ log N at lg
  change 4/r^(B+2) ≤ log N at hi
  change 2 ≤ (N:ℝ)^r at ge
  change (J:ℝ) ≤ (N:ℝ)^r at large
  change 32*log N^(B+3) ≤ (N:ℝ)^(r/2) at fee
  let Y := (N:ℝ)^r
  let X := ⌊(N:ℝ)^(4*r)⌋₊
  have one : 1 ≤ (N:ℝ) := by exact_mod_cast np
  have q : 0 < (N:ℝ) := Nat.cast_pos.mpr np
  have xp : 1 ≤ X := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow one (by positivity))
  have z := log_nonneg (by exact_mod_cast xp : 1 ≤ (X:ℝ))
  have u : log X ≤ log N := log_le_log (Nat.cast_pos.mpr xp)
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(4*r))).trans
      ((rpow_le_rpow_of_exponent_le one ru).trans_eq (rpow_one _)))
  have a : Y^4 < (X:ℝ)+1 := by
    unfold Y X
    rw [← Real.rpow_mul_natCast q.le, Nat.cast_ofNat,mul_comm r]
    exact Nat.lt_floor_add_one _
  obtain ⟨lo,top⟩ := mem_Icc.mp ht
  have bound := split_bound (B:=B+2) xp lo ge a
    (fun K hK => hJ K (Nat.cast_le.mp (large.trans hK)))
  have card : ((2*t).divisors.card:ℝ) ≤ 2*(N:ℝ)^(r/2) := by
    refine (Erdos287.Scheme16Div.card_mul_real 2 t).trans ?_
    rw [show (Nat.divisors 2).card = 2 by decide,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (div t top) (by norm_num)
  have p := Real.rpow_pos_of_pos q (r/2)
  have e : (N:ℝ)^r = ((N:ℝ)^(r/2))^2 := by
    rw [← Real.rpow_mul_natCast q.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]
  have w := mul_le_mul_of_nonneg_right bound (pow_nonneg (zero_le_one.trans lg) B)
  rw [add_mul,Real.log_rpow q,e] at w
  exact w.trans ((add_le_add (short_cost B lg u rp hi)
    (tail_cost B lg u z p (by positivity) card fee)).trans (by norm_num))

end CoprimeLocal

theorem movingCoprime_of_summatoryMobiusPolylog (h : SummatoryMobiusPolylog)
    {η : ℝ} (ep : 0 < η) (eu : η ≤ 1) :
    MovingCoprime (fun N => ⌊(N:ℝ)^η⌋₊) := by
  have x := CoprimeLocal.transfer h (show 0 < η/4 by positivity)
    (show 4*(η/4) ≤ 1 by linarith)
  rwa [show 4*(η/4) = η by ring] at x

end
end Erdos287PrimeTheory.Fusion
