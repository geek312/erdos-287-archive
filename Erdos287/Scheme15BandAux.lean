import Erdos287.Scheme15BandLift
import Erdos287.Scheme15BandTarget

/-! All auxiliary primes can be adjoined. Each one costs at most 2/r in
reciprocal mass. The support bound is preserved at every step. -/
namespace Erdos287.Scheme15Band
open Real Finset Filter Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1200000

variable {W p : ℕ} {R : Finset ℕ}

def modulus (W : ℕ) (R : Finset ℕ) := (∏ r ∈ R,r)*Nat.lcmUpto (cut W)

theorem avoid (hp : p.Prime) (big : cut W < p) (out : p ∉ R)
    (pr : ∀ r ∈ R, Nat.Prime r) : ¬p ∣ modulus W R := by
  induction R using Finset.induction_on with
  | empty =>
    simpa [modulus] using higher_power (b:=0) hp (show cut W < p^(0+1) by simpa)
  | @insert q R h ih =>
    have n : p ≠ q := fun e => out (mem_insert.mpr (Or.inl e))
    have nd := ih (fun k => out (mem_insert_of_mem k))
      (fun r hr => pr r (mem_insert_of_mem hr))
    rw [modulus,prod_insert h,mul_assoc]
    intro d
    exact n ((Nat.prime_dvd_prime_iff_eq hp (pr q (mem_insert_self _ _))).mp
      ((hp.dvd_mul.mp d).resolve_right nd))

theorem large_modulus :
    ∏ r ∈ R,r ≤ modulus W R := Nat.le_mul_of_pos_right _ (Nat.lcmUpto_pos _)

def Step (W : ℕ) (r : ℕ) :=
  r.Prime ∧ cut W < r ∧ (W:ℝ)/r ≤ cut W ∧ Fill r ((W:ℝ)/r)

theorem extend (wp : 0<W) (initial : Grid W (Nat.lcmUpto (cut W)) (κ W))
    (steps : ∀ r ∈ R, Step W r) :
    Grid W (modulus W R) (κ W+2*(∑ r ∈ R, (1:ℝ)/r)) := by
  induction R using Finset.induction_on with
  | empty => simpa [modulus] using initial
  | @insert r R h ih =>
    have rest (q) (hq : q ∈ R) := steps q (mem_insert_of_mem hq)
    obtain ⟨prime,high,short,fill⟩ := steps r (mem_insert_self _ _)
    have pos : 0 < modulus W R := (prod_pos (fun q hq => (rest q hq).1.pos)).trans_le
      large_modulus
    have m : modulus W (insert r R) = r * modulus W R := by
      rw [modulus,modulus,prod_insert h,mul_assoc]
    rw [m,sum_insert h,show κ W + 2*(1/(r:ℝ) + ∑ q ∈ R, (1:ℝ)/q) =
      κ W + 2*(∑ q ∈ R, (1:ℝ)/q) + 2/r by ring]
    exact lift_prime (ih rest) pos (dvd_mul_left _ _) wp prime
      (avoid prime high h (fun q hq => (rest q hq).1)) short fill

theorem local_expansion (hp : p.Prime) (wp : W ≤ p) (b : Base W)
    (initial : Grid W (Nat.lcmUpto (cut W)) (κ W))
    (steps : ∀ r ∈ R, Step W r) (outside : p ∉ R) (high : cut W < p)
    (sz : p^2 ≤ modulus W R) (cost : 2*(∑ r ∈ R, (1:ℝ)/r) ≤ κ W) : Fill p W :=
  fill_grid hp wp b sz (avoid hp high outside (fun q hq => (steps q hq).1))
    (by linarith only [cost]) (extend (by have := b.1; omega) initial steps)

end
end Erdos287.Scheme15Band
