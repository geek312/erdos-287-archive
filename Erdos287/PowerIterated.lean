import Erdos287.PowerTest
/-! Alternate evaluation of the same modular order test for large exponents. -/
namespace Erdos287.Power
open Erdos287Certificate
private theorem iterModAux_eq (fuel a e m acc : ℕ) (hm : 0 < m)
    (he : e < 2 ^ fuel) (hacc : acc < m) :
    powModAux fuel a e m acc = (acc * a ^ e) % m := by
  induction fuel generalizing a e acc with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, powModAux, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    by_cases hz : e = 0
    · simp [hz, powModAux, Nat.mod_eq_of_lt hacc]
    rw [powModAux, if_neg hz]
    rw [pow_succ] at he
    have hhalf : e / 2 < 2 ^ f := by omega
    have hsquare := (Nat.mod_modEq (a * a) m).pow (e / 2)
    by_cases hodd : e % 2 = 1
    · rw [if_pos hodd, ih _ _ _ hhalf (Nat.mod_lt _ hm)]
      calc
        _ = ((acc * a) * (a * a) ^ (e / 2)) % m := (Nat.mod_modEq _ _).mul hsquare
        _ = _ := by
          have h : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [h]
          rw [pow_succ, pow_mul, sq]
          ring_nf
    · rw [if_neg hodd, ih _ _ _ hhalf hacc]
      calc
        _ = (acc * (a * a) ^ (e / 2)) % m := hsquare.mul_left acc
        _ = _ := by
          have h : e = 2 * (e / 2) := by omega
          conv_rhs => rw [h]
          rw [pow_mul, sq]

def iterQ (q n : ℕ) : ℕ → ℕ
  | 0 => 64 % n
  | s+1 => powModAux 40 (iterQ q n s) q n 1

def okIter (r : Row) : Bool :=
  let n := r.z+1
  let w := iterQ r.q n (r.s-1)
  decide (2 < n ∧ r.z < 2^7000 ∧ r.q < 2^40) &&
  (Nat.gcd (w-1) n == 1) && (powModAux 40 w r.q n 1 == 1)


private theorem iterQ_spec {q n : ℕ} (hn : 2 < n) (hq : q < 2^40) (k : ℕ) :
    iterQ q n k = 2^(6*q^k) % n := by
  induction k with
  | zero => simp only [iterQ,pow_zero,mul_one]; rfl
  | succ k ih =>
    rw [iterQ, iterModAux_eq _ _ _ _ _ (by omega) hq (by omega), one_mul, ih]
    rw [pow_succ q k, ← mul_assoc, pow_mul 2 (6*q^k) q]
    exact (Nat.mod_modEq _ _).pow q

private theorem iter_ok {r : Row} (hs : 0 < r.s) (hq : 2436559 < r.q)
    (ok : okIter r = true) : orderOK r.q r.z = true := by
  have ok' := ok
  simp only [okIter, Bool.and_eq_true, decide_eq_true_eq] at ok'
  have hn := ok'.1.1.1
  have hz := ok'.1.1.2.1
  have hq' := ok'.1.1.2.2
  have exp : r.z / r.q = 6 * r.q^(r.s-1) := by
    have e : r.z = 6 * r.q^(r.s-1) * r.q := by
      rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hs];rfl
    rw [e,Nat.mul_div_cancel _ (by omega : 0 < r.q)]
  have hw : powModAux 7000 2 (r.z/r.q) (r.z+1) 1 = iterQ r.q (r.z+1) (r.s-1) := by
    rw [iterModAux_eq _ _ _ _ _ (by omega) ((Nat.div_le_self _ _).trans_lt hz) (by omega),
        one_mul, exp, iterQ_spec hn hq']
  unfold orderOK
  dsimp only
  rw [hw]
  exact ok

def optimizedValid (r : Row) : Bool :=
  if r.q == 21743067953 then
    decide (2436559 < r.q ∧ 0 < r.s ∧ r.z+1 < (r.q^r.s)^2) &&
    certify r.q [2] r.proofTree && okIter r
  else r.valid

def optimizedTest (l u : ℕ) : List Row → Bool
  | [] => decide (u ≤ l)
  | r :: rs => optimizedValid r && decide (r.z ≤ l) && optimizedTest r.stop u rs

private theorem valid_of_optimized {r : Row} (hr : optimizedValid r = true) :
    r.valid = true := by
  unfold optimizedValid at hr
  split at hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr.1, iter_ok hr.1.1.2.1 hr.1.1.1 hr.2⟩
  · exact hr

theorem test_of_optimized {l u : ℕ} {rs : List Row} (h : optimizedTest l u rs = true) :
    test l u rs = true := by
  induction rs generalizing l with
  | nil => exact h
  | cons x xs ih =>
    simp only [optimizedTest, Bool.and_eq_true] at h
    simp only [test, Bool.and_eq_true]
    exact ⟨⟨valid_of_optimized h.1.1,h.1.2⟩,ih h.2⟩

end Erdos287.Power
