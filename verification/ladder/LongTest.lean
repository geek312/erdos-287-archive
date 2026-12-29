import Erdos287.PowerTest

/-! A Lucas witness for 6q^s + 1. Only the base prime has a bit bound.
The exponent s is unbounded. Each step is one short exponentiation. -/
namespace Erdos287.LongPower
open Erdos287.Power Erdos287Certificate

def repeatQ (q n a : ℕ) : ℕ → ℕ
  | 0 => a % n
  | s+1 => powMod (repeatQ q n a s) q n

def lucas (q s a : ℕ) : Bool :=
  let p := 6*q^s+1
  let w := repeatQ q p a (s-1)
  let u := powMod w q p
  u^6 % p == 1 && !(u^3 % p == 1) && !(u^2 % p == 1) && !(w^6 % p == 1)

abbrev Entry := Erdos287.Power.Row × ℕ

def valid (r : Erdos287.Power.Row) (a : ℕ) : Bool :=
  decide (2436559 < r.q ∧ r.q < 2^40 ∧ 0 < r.s) &&
  certify r.q [2] r.proofTree && lucas r.q r.s a

def test (l u : ℕ) : List Entry → Bool
  | [] => decide (u ≤ l)
  | (r,a)::xs => valid r a && decide (r.z ≤ l) && test r.stop u xs

end Erdos287.LongPower
