import Erdos287.Scheme16KernelDefs

/-! Power bounds with an explicit allowance for adding two nonnegative terms. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

def Upper (X v e : ℝ) : Prop := 0 ≤ v ∧ v ≤ X^e

variable {X v w e f z : ℝ}

theorem Upper.mono (b : Upper X v e) (x : 1 ≤ X) (l : e ≤ f) : Upper X v f :=
  ⟨b.1,b.2.trans (rpow_le_rpow_of_exponent_le x l)⟩

theorem Upper.mul (b : Upper X v e) (x : 1 ≤ X) (c : Upper X w f) :
    Upper X (v*w) (e+f) := by
  rw [Upper,rpow_add (zero_lt_one.trans_le x)]
  exact ⟨mul_nonneg b.1 c.1,mul_le_mul b.2 c.2 c.1 (b.1.trans b.2)⟩

theorem Upper.add (b : Upper X v e) (x : 1 ≤ X) (two : 2 ≤ X^z)
    (c : Upper X w e) : Upper X (v+w) (e+z) := by
  rw [Upper,rpow_add (zero_lt_one.trans_le x)]
  refine ⟨add_nonneg b.1 c.1,?_⟩
  exact (add_le_add b.2 c.2).trans (by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left two (b.1.trans b.2))

theorem Upper.pow (b : Upper X v e) (x : 1 ≤ X) (n : ℕ) :
    Upper X (v^n) (e*n) := by
  rw [Upper,rpow_mul_natCast (zero_le_one.trans x)]
  exact ⟨pow_nonneg b.1 _,pow_le_pow_left₀ b.1 b.2 _⟩

theorem Upper.real (b : Upper X v e) (x : 1 ≤ X) (u : 0 ≤ f) :
    Upper X (v^f) (e*f) := by
  rw [Upper,rpow_mul (zero_le_one.trans x)]
  exact ⟨rpow_nonneg b.1 _,rpow_le_rpow b.1 b.2 u⟩

theorem Upper.sqrt (b : Upper X v e) (x : 1 ≤ X) :
    Upper X (√v) (e*(1/2)) := by
  rw [Real.sqrt_eq_rpow]
  exact b.real x (by norm_num)

theorem reciprocal (x : 1 ≤ X) (low : X^e ≤ v) : Upper X (1/v) (-e) := by
  have xp := zero_lt_one.trans_le x
  rw [Upper,Real.rpow_neg xp.le,← one_div]
  have a := Real.rpow_pos_of_pos xp e
  exact ⟨div_nonneg zero_le_one (a.le.trans low),one_div_le_one_div_of_le a low⟩

theorem slack_bound (x : 1 ≤ X) (two : 2 ≤ X^z) (h : 1 ≤ X^e) : 0 ≤ e := by
  have xg : 1 < X := by
    rcases x.eq_or_lt with u|u
    · rw [← u,one_rpow] at two
      linarith
    exact u
  exact (Real.rpow_le_rpow_left_iff xg).mp (by simpa using h : X^(0:ℝ) ≤ X^e)

end
end Erdos287.Scheme16Kernel
