import Erdos287.Scheme16FiveGridProfile
import Erdos287.Scheme16FiveGridHeight

/-! Six simultaneous checks of the two bit budgets, using only integers
of at most 2660 bits and a logarithm bounded by its defining inequality. -/
namespace Erdos287.Scheme16FiveGrid
open Finset Scheme14FiveCRT Scheme12ExplicitFar

def H (d : ℕ) := if d = 77 then 2659 else if d = 22 then 2657 else 2656
def h (d : ℕ) := if d = 77 then 2131 else if d = 22 then 2130 else
  if d = 1 ∨ d = 7 then 2128 else 2129
def q (d : ℕ) := if d = 77 then 1073 else if d = 22 then 1072 else
  if d ≤ 2 then 1069 else 1070

def n : ℕ := 2^525
def J := 2*5*n^2+1
def R (d : ℕ) := (B d+5001)*(J+1)
def Y (d : ℕ) := (d+3)*(2*R d)+J
def bits (d z : ℕ) := 1+10*n^2*(2*(B d*Y d+1)+z)

theorem budget {d : ℕ} (hd : d = 1 ∨ selected d) :
    (1 ≤ B d ∧ B d ≤ B d*Y d+1) ∧ Y d + 1 ≤ 2^q d ∧
    5*n*bits d (q d) < 2^H d ∧ 256+bits d (q d) ≤ 2^h d ∧
    H d ≤ 2659 ∧ h d ≤ 2131 := by
  rcases hd with rfl | (rfl | rfl | rfl | rfl | rfl) <;> decide +kernel

theorem array {d : ℕ} (hd : d = 1 ∨ selected d) :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower (h d) ∧
      ∃ x : ArrayData (position d) n (2*Δ) L,
      (∏ z : Fin 5 × Fin n, x.site z.1 z.2) ≤ tower (H d) := by
  obtain ⟨pm,bm,pk,bb,dv,ds⟩ := valid hd
  obtain ⟨small,logarithm,total,site,_⟩ := budget hd
  have step : bits d (Nat.clog 2 (Y d+1)) ≤ bits d (q d) := by
    unfold bits
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.clog_le_of_le_pow logarithm) _)) _
  exact tight_array (n:=n) (k:=d+3) (B:=B d) (j:=J) (r:=R d) (y:=Y d)
    (e:=10) (position d) (ordinate d) 4 (by decide +kernel)
    (fun i j ij => pm i j ij) (fun i j ij => bm i j ij) pk bb dv ds
    (pow_pos (by decide : (0:ℕ)<2) _) (by decide) (by decide +kernel)
    rfl rfl rfl small ((Nat.mul_le_mul_left _ step).trans_lt total)
    ((Nat.add_le_add_left step _).trans site)

end Erdos287.Scheme16FiveGrid

