import Erdos287.Scheme15FiberPhase

/-! The common determinant of the two Type II inverse phases.
All identities of fractional phases are stated after clearing denominators. -/
namespace Erdos287.Scheme15Repair

def invNum (a m : ℕ) : ℤ := ((a : ZMod m)⁻¹).val

theorem invNum_spec {a M : ℕ} [NeZero M] (ha : Nat.Coprime a M) :
    (a:ℤ) * invNum a M ≡ 1 [ZMOD (M:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  unfold invNum
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr ha)

/-- Reducing an inverse modulo a divisor and cancelling a unit in the
denominator can be done in either order. -/
theorem lower_inv {m M a b : ℕ} [NeZero m] [NeZero M]
    (div : m ∣ M) (h : Nat.Coprime (a*b) M) :
    invNum a m ≡ (b:ℤ)*invNum (a*b) M [ZMOD (m:ℤ)] := by
  have ha := (Nat.coprime_mul_iff_left.mp h).1.of_dvd_right div
  have spec := (invNum_spec h).of_dvd (show (m:ℤ) ∣ M by exact_mod_cast div)
  rw [Nat.cast_mul,mul_assoc] at spec
  have eq := (invNum_spec ha).trans spec.symm
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_mul (↑a : ℤ),Int.cast_natCast] at eq
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp
    (((ZMod.isUnit_iff_coprime a m).mpr ha).mul_right_inj.mp eq)

theorem typeII_support {q g n n' d c : ℕ} (ho : Odd (q*g*n*n')) :
    Nat.Coprime (q*g*n*n'*d) (2*c) ↔
      Odd d ∧ Nat.Coprime (q*g*d*n) c ∧ Nat.Coprime (q*g*d*n') c := by
  rw [Nat.coprime_mul_iff_right,Nat.coprime_two_right,Nat.odd_mul,and_iff_right ho]
  simp only [Nat.coprime_mul_iff_left]
  tauto

/-- The second spectral index is two. The left side uses the
two inverses modulo c, while the right side has one inverse modulo 2c. -/
theorem typeII_phase_identity {q g n n' d c : ℕ} [NeZero c]
    (ho : Odd (q*g*n*n')) (hd : Odd d)
    (hn : Nat.Coprime (q*g*d*n) c) (hn' : Nat.Coprime (q*g*d*n') c)
    (A t h h' : ℤ) :
    2 * (A*t*h*invNum (q*g*d*n) c - A*t*h'*invNum (q*g*d*n') c) ≡
      2*A*t*(h*n'-h'*n)*invNum (q*g*n*n'*d) (2*c) [ZMOD 2*(c:ℤ)] := by
  have both := (typeII_support ho).mpr ⟨hd,hn,hn'⟩
  have e : q*g*d*n*n' = q*g*n*n'*d := by ring
  have e' : q*g*d*n'*n = q*g*n*n'*d := by ring
  have left := lower_inv (dvd_mul_left c 2) (e.symm ▸ both :
    Nat.Coprime (q*g*d*n*n') (2*c))
  have right := lower_inv (dvd_mul_left c 2) (e'.symm ▸ both :
    Nat.Coprime (q*g*d*n'*n) (2*c))
  rw [e] at left
  rw [e'] at right
  have line := (left.mul_left (A*t*h)).sub (right.mul_left (A*t*h'))
  exact (Int.ModEq.mul_left' (c := 2) line).trans (by ring_nf; rfl)

end Erdos287.Scheme15Repair
