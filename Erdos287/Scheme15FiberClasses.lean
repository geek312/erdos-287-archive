import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The two residue labels introduced before the second Type II
Cauchy inequality. All differences, quotients and frequencies are signed. -/
namespace Erdos287.Scheme15Repair

def label (L q : ℕ) (x : ℤ × ℤ) : ZMod L × ZMod q := (x.1,x.2)

theorem label_eq_iff (L q : ℕ) (x y : ℤ × ℤ) :
    label L q x = label L q y ↔ (L:ℤ) ∣ x.1-y.1 ∧ (q:ℤ) ∣ x.2-y.2 := by
  rw [eq_comm]
  unfold label
  rw [Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- An ordered pair in an opened square contributes in precisely one
fiber if the two divisibility tests hold, and in none otherwise. -/
theorem typeII_fiber_unique (t : ℤ) (l F q g : ℕ) (x y : ℤ × ℤ) :
    let L := t.natAbs*l*F*q*g
    (∃! z : ZMod L × ZMod q, label L q x = z ∧ label L q y = z) ↔
      (L:ℤ) ∣ x.1-y.1 ∧ (q:ℤ) ∣ x.2-y.2 := by
  intro L
  rw [← label_eq_iff]
  constructor
  · rintro ⟨z,⟨a,b⟩,_⟩
    exact a.trans b.symm
  · intro h
    exact ⟨label L q x,⟨rfl,h.symm⟩,fun _ hy => hy.1.symm⟩

/-- The enlarged modulus absorbs t exactly, regardless of its sign or
its common factors with lFqg. No modular inverse of t is needed. -/
theorem typeII_quotient_class (t n₁ n z s : ℤ) (l F q g : ℕ)
    (ht : t ≠ 0) (hs : n₁-n = t*s)
    (hz : (n : ZMod (t.natAbs*l*F*q*g)) = ↑z) :
    t ∣ n₁-z ∧ (n₁-z)/t ≡ s [ZMOD ↑(l*F*q*g : ℕ)] := by
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub n z _).mp hz
  let M : ℤ := ↑(l*F*q*g : ℕ)
  have nh : 0 ≤ M := Int.natCast_nonneg _
  have e : (↑(t.natAbs*l*F*q*g : ℕ) : ℤ) = |t*M| := by
    rw [abs_mul,abs_of_nonneg nh]
    unfold M
    simp only [Nat.cast_mul,Int.natCast_natAbs]
    ring
  rw [e,abs_dvd] at h
  obtain ⟨k,hk⟩ := h
  have rep : n₁-z = t*(s-M*k) := by
    calc
      _ = (n₁-n) - (z-n) := by ring
      _ = _ := by rw [hs,hk]; ring
  rw [rep,Int.mul_ediv_cancel_left _ ht]
  refine ⟨dvd_mul_right _ _, Int.modEq_iff_dvd.mpr ?_⟩
  rw [sub_sub_cancel]
  exact dvd_mul_right _ _

end Erdos287.Scheme15Repair
