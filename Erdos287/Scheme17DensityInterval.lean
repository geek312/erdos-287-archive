import Erdos287.Scheme17DensityLift

/-! Common zero-frequency term and interval rounding in the three comparison products. -/
namespace Erdos287.Scheme17Density
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


variable {a b d e X Y : ℕ}

def τ (d : ℕ) : ℝ := d.divisors.card

def baseline (d e : ℕ) : ℝ := 1 / ((d.lcm e:ℝ) * (d.gcd e).totient)

def mixed (X Y d b e : ℕ) : ℝ :=
  (∑ m ∈ Ico X Y, if m ≡ b [MOD e] ∧ d.Coprime m then (1:ℝ) else 0) / d.totient

def comparison (X Y d e : ℕ) : ℝ :=
  (∑ m ∈ Ico X Y, if (d.lcm e).Coprime m then (1:ℝ) else 0) /
    ((d.totient:ℝ)*e.totient)

def error (X Y a d b e : ℕ) : ℝ :=
  |mixed X Y d b e - (Y-X:ℝ) * baseline d e| +
  |mixed X Y e a d - (Y-X:ℝ) * baseline d e| +
  |comparison X Y d e - (Y-X:ℝ) * baseline d e|

theorem lift_interval (hd : 0 < d) (he : 0 < e) (hb : b.Coprime e) (xy : X ≤ Y) :
    |(∑ m ∈ Ico X Y, if m ≡ b [MOD e] ∧ d.Coprime m then (1:ℝ) else 0) -
      ((Y-X:ℝ) / (d.lcm e:ℝ)) * ((d.lcm e).totient/e.totient:ℝ)| ≤ 2 * τ d := by
  rw [sum_Ico_eq_sub _ xy,← mixed_period hd he hb]
  change |lifts Y d b e - lifts X d b e - _| ≤ _
  rw [sub_div,sub_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (lifts_round hd he) (lifts_round hd he)).trans_eq
    (two_mul (τ d)).symm)

theorem comparison_density (hd : 0 < d) (he : 0 < e) (t : ℝ) :
    (t / (d.lcm e:ℝ) * (d.lcm e).totient) / ((d.totient:ℝ) * e.totient) =
      t * baseline d e := by
  have hl : (0:ℝ) < (d.lcm e).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.lcm_pos hd he)
  rw [← Nat.cast_mul, ← totient_lcm_gcd,Nat.cast_mul, mul_comm _ ((d.gcd e).totient:ℝ),
    mul_div_mul_right _ _ hl.ne']
  unfold baseline
  ring

theorem mixed_density (hd : 0 < d) (he : 0 < e) (hb : b.Coprime e) (t : ℝ) :
    (t / (d.lcm e:ℝ) * lifts (d.lcm e) d b e) / d.totient =
      t * baseline d e := by
  rw [mixed_period hd he hb,← comparison_density hd he, ← mul_div_assoc, div_div,
    mul_comm (e.totient:ℝ)]

theorem mixed_round (hd : 0 < d) (he : 0 < e) (hb : b.Coprime e) (xy : X ≤ Y) :
    |mixed X Y d b e - (Y-X:ℝ) * baseline d e| ≤ 2 * τ d / d.totient := by
  rw [mixed,← mixed_density hd he hb,← sub_div,abs_div,Nat.abs_cast,mixed_period hd he hb]
  exact div_le_div_of_nonneg_right (lift_interval hd he hb xy) (by positivity)

theorem comparison_round (hd : 0 < d) (he : 0 < e) (xy : X ≤ Y) :
    |comparison X Y d e - (Y-X:ℝ) * baseline d e| ≤
      2 * τ (d.lcm e) / ((d.totient:ℝ)*e.totient) := by
  rw [comparison,← comparison_density hd he,← sub_div,abs_div,abs_of_nonneg
    (show 0 ≤ (d.totient:ℝ)*e.totient by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.modEq_one,true_and,Nat.lcm_one_right,Nat.totient_one,Nat.cast_one,div_one]
    using lift_interval (Nat.lcm_pos hd he) Nat.one_pos (Nat.coprime_one_right 0) xy

theorem interval_error (hd : 0 < d) (he : 0 < e) (ha : a.Coprime d) (hb : b.Coprime e)
    (xy : X ≤ Y) :
    error X Y a d b e ≤ 2 * τ d / d.totient + 2 * τ e / e.totient +
      2 * τ (d.lcm e) / ((d.totient:ℝ)*e.totient) := by
  have h := mixed_round he hd ha xy
  have eq : baseline e d = baseline d e := by
    rw [baseline,baseline,Nat.lcm_comm,Nat.gcd_comm]
  rw [eq] at h
  exact add_le_add (add_le_add (mixed_round hd he hb xy) h) (comparison_round hd he xy)

end
end Erdos287.Scheme17Density

