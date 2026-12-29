import Erdos287_Prime_Certificate

/-! Integer tests for the prime power ladder. Each factor base has a
recursive Lucas certificate. The outer primality test is one-sided. -/
namespace Erdos287.Power
open Erdos287Certificate

abbrev Node := ℕ × ℕ × List ℕ

def shortPow (a e p : ℕ) := powModAux 40 (a%p) e p (1%p)

def nodeOK (known : List ℕ) (v : Node) : Bool :=
  let (p,a,fs) := v
  decide (1 < p ∧ p < 2^40) &&
  (fs.prod == p-1) && (shortPow a (p-1) p == 1) &&
  fs.all (fun r => known.contains r && !(shortPow a ((p-1)/r) p == 1))

def certify (q : ℕ) (known : List ℕ) : List Node → Bool
  | [] => known.contains q
  | v :: vs => nodeOK known v && certify q (v.1 :: known) vs

structure Row where
  q : ℕ
  s : ℕ
  proofTree : List Node

def Row.z (r : Row) := 6 * r.q ^ r.s
def Row.stop (r : Row) := 271*r.z/100

def orderOK (q z : ℕ) : Bool :=
  let p := z+1
  let w := powModAux 7000 2 (z/q) p 1
  decide (2 < p ∧ z < 2^7000 ∧ q < 2^40) &&
  (Nat.gcd (w-1) p == 1) && (powModAux 40 w q p 1 == 1)

def Row.valid (r : Row) : Bool :=
  decide (2436559 < r.q ∧ 0 < r.s ∧ r.z+1 < (r.q^r.s)^2) &&
  certify r.q [2] r.proofTree && orderOK r.q r.z

def test (l u : ℕ) : List Row → Bool
  | [] => decide (u ≤ l)
  | r :: rs => r.valid && decide (r.z ≤ l) && test r.stop u rs

end Erdos287.Power
