import Erdos287.Scheme14FiveCRT

/-! The three-row certificate. The distinct secant slopes are 1, 3/2
and 2. For any dyadic number of columns the log-height grows at most
as a fixed constant times the fifth power of the number of columns. -/
namespace Erdos287.Scheme14ThreeGrid
open Finset Scheme14FiveCRT
open Scheme12ExplicitFar (tower)
noncomputable section

def position (i : Fin 3) : ℕ := i.val
def ordinate : Fin 3 → ℕ := ![0,1,3]

theorem profile :
    (∀ i, position i ≤ 2) ∧ (∀ i, ordinate i ≤ 3) ∧
    (∀ i h : Fin 3, i < h → ordinate i < ordinate h) ∧
    (∀ i h : Fin 3, i < h → ordinate h - ordinate i ∣ ordinate 2 - ordinate i) := by
  decide +kernel

theorem secants :
    ∀ i h : Fin 3, i < h → ∀ j l : Fin 3, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l := by
  decide +kernel

def J (n : ℕ) := 2*3*n^2+1
def R (n : ℕ) := (3+5001)*(J n+1)
def Y (n : ℕ) := 2*(2*R n)+J n
def exponent (n : ℕ) :=
  3*n*(1+3*n^2*(2*(3*Y n+1)+Nat.clog 2 (Y n+1)))

theorem estimate {n : ℕ} (h : 2 ≤ n) : exponent n < 2^23*n^5 := by
  have h2 : 4 ≤ n^2 := by nlinarith
  have y : Y n ≤ 131072*n^2 := by unfold Y R J; omega
  have lg : Nat.clog 2 (Y n+1) ≤ Y n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self)
  have main : 2*(3*Y n+1)+Nat.clog 2 (Y n+1) ≤ 917505*n^2 := by omega
  have t := Nat.mul_le_mul_left (3*n^2) main
  rw [show 3*n^2*(917505*n^2) = 2752515*n^4 by ring] at t
  have pp : 0 < n := by omega
  have lt : 1+3*n^2*(2*(3*Y n+1)+Nat.clog 2 (Y n+1)) ≤ 2752516*n^4 := by
    have : 0 < n^4 := by positivity
    omega
  exact (Nat.mul_le_mul_left (3*n) lt).trans_lt (by
    rw [show 3*n*(2752516*n^4) = 8257548*n^5 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

theorem dyadic_bound {r : ℕ} (hr : 0 < r) : exponent (2^r) < 2^(5*r+23) := by
  rw [Nat.add_comm, pow_add, Nat.mul_comm 5 r, pow_mul]
  exact estimate (Nat.le_self_pow hr.ne' _)

theorem array {r : ℕ} (hr : 0 < r) :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ ∃ x : ArrayData position (2^r) (2*Δ) L,
      (∏ z : Fin 3 × Fin (2^r), x.site z.1 z.2) ≤ tower (5*r+23) := by
  refine @make_array 3 (2^r) 3 2 (J (2^r)) (R (2^r)) (Y (2^r)) 3 (5*r+23)
    position ordinate 2 (by decide +kernel) (fun _ _ h => h)
    (fun i h ih => profile.2.2.1 i h ih) profile.1 profile.2.1 profile.2.2.2 secants
    (by positivity) (by decide) (by decide +kernel) rfl rfl rfl ?_ (dyadic_bound hr)
  unfold Y R J
  omega

end
end Erdos287.Scheme14ThreeGrid
