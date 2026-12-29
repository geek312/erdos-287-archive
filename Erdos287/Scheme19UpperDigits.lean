import Erdos287.Scheme7Construction

namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}


open private lcmUpTo_eq from Erdos287.SharedBasic

def radix (m i j : ℕ) := m-i + m*j
def spacing (m : ℕ) := lcmUpTo (m^2)
def blockGap (m D i j : ℕ) := 1+spacing m * (D+radix m i j)

theorem ap_spacing_pos (m : ℕ) : 0 < spacing m := by
  rw [spacing,lcmUpTo_eq]
  exact Nat.lcmUpto_pos _

theorem ap_radix_bounds (hi : i < m) (hj : j < m) :
    1 ≤ radix m i j ∧ radix m i j ≤ m^2 := by
  have y := Nat.mul_le_mul_left m hj
  rw [Nat.mul_succ] at y
  rw [radix,sq]
  omega

theorem ap_radix_strict (hk : k < m) (h : j < l) : radix m i j < radix m k l := by
  have y := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at y
  unfold radix
  omega

theorem ap_radix_unique (hi : i < m) (hk : k < m) (eq : radix m i j = radix m k l) :
    i = k ∧ j = l := by
  have e : j = l := le_antisymm
    (le_of_not_gt fun h => (ap_radix_strict hi h).ne eq.symm)
    (le_of_not_gt fun h => (ap_radix_strict hk h).ne eq)
  subst l
  unfold radix at eq
  omega

/-- Eliminate the common slope before using the lcm. The offset D
drops out, even when it is larger than the digit range. -/
theorem ap_offset_coprime {u v : ℕ} (hu : u ≤ m^2) (hv : v ≤ m^2) (hne : u ≠ v) (D : ℕ) :
    Nat.Coprime (1+spacing m*(D+u)) (1+spacing m*(D+v)) := by
  let T := spacing m
  let g := Nat.gcd (1+T*(D+u)) (1+T*(D+v))
  have x : g ∣ 1+T*(D+u) := Nat.gcd_dvd_left _ _
  have y : g ∣ 1+T*(D+v) := Nat.gcd_dvd_right _ _
  have a : g ∣ (D+v) + T*(D+u)*(D+v) := by
    rw [show (D+v) + T*(D+u)*(D+v) = (1+T*(D+u))*(D+v) by ring]
    exact dvd_mul_of_dvd_left x _
  have b : g ∣ (D+u) + T*(D+u)*(D+v) := by
    rw [show (D+u) + T*(D+u)*(D+v) = (1+T*(D+v))*(D+u) by ring]
    exact dvd_mul_of_dvd_left y _
  have d : g ∣ T := by
    change g ∣ lcmUpTo (m^2)
    rcases lt_or_gt_of_ne hne with h|h
    · have dv := Nat.dvd_sub a b
      rw [Nat.add_sub_add_right,Nat.add_sub_add_left] at dv
      exact dv.trans (dvd_lcmUpTo (by omega) (by omega)).1
    have dv := Nat.dvd_sub b a
    rw [Nat.add_sub_add_right,Nat.add_sub_add_left] at dv
    exact dv.trans (dvd_lcmUpTo (by omega) (by omega)).1
  have one := Nat.dvd_sub x (dvd_mul_of_dvd_left d (D+u))
  rw [Nat.add_sub_cancel] at one
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one one)

theorem ap_pairwise_coprime (hi : i < m) (hj : j < m) (hk : k < m) (hl : l < m)
    (ne : (i,j) ≠ (k,l)) (D : ℕ) :
    Nat.Coprime (blockGap m D i j) (blockGap m D k l) := by
  apply ap_offset_coprime (ap_radix_bounds hi hj).2 (ap_radix_bounds hk hl).2
  intro h
  exact ne (Prod.ext (ap_radix_unique hi hk h).1 (ap_radix_unique hi hk h).2)

end
end Erdos287.Scheme19Upper
