import Erdos287.Scheme18TripleFourier

namespace Erdos287.Scheme18Triple
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {q : ℕ} [NeZero q]

theorem conj_add (x : ZMod q) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h := AddChar.starComp_eq_inv (φ:=(ZMod.stdAddChar : AddChar (ZMod q) ℂ))
    (by rw [ZMod.ringChar_zmod_n];exact NeZero.pos q)
  exact (congrArg (fun f : AddChar (ZMod q) ℂ => f x) h).trans (AddChar.inv_apply _ _)

theorem shifted_inner (a c z : ZMod q) (d u v : (ZMod q)ˣ) :
    ∑ b : ZMod q, ZMod.stdAddChar (a*(↑u:ZMod q) + b*(↑(u⁻¹):ZMod q)) *
      conj (ZMod.stdAddChar (c*(↑v:ZMod q) + ((↑d:ZMod q)*b+z)*(↑(v⁻¹):ZMod q))) =
    if v = d*u then (q:ℂ)*ZMod.stdAddChar ((a-c*(↑d:ZMod q))*(↑u:ZMod q) + (-z*(↑(d⁻¹):ZMod q))*(↑(u⁻¹):ZMod q)) else 0 := by
  have e (b : ZMod q) :
      a*(↑u:ZMod q) + b*(↑(u⁻¹):ZMod q) + -(c*(↑v:ZMod q) + ((↑d:ZMod q)*b+z)*(↑(v⁻¹):ZMod q)) =
      (a*(↑u:ZMod q) - c*(↑v:ZMod q) - z*(↑(v⁻¹):ZMod q)) + b*((↑(u⁻¹):ZMod q) - (↑d:ZMod q)*(↑(v⁻¹):ZMod q)) := by ring
  simp_rw [conj_add,←AddChar.map_add_eq_mul,e,AddChar.map_add_eq_mul]
  rw [←mul_sum,orthogonal]
  have eq : (↑(u⁻¹):ZMod q) - (↑d:ZMod q)*(↑(v⁻¹):ZMod q) = 0 ↔ v = d*u := by
    rw [sub_eq_zero,←Units.val_mul,Units.val_inj]
    constructor
    · intro h
      have h1 := congrArg Inv.inv h
      rw [inv_inv,mul_inv_rev,inv_inv] at h1
      rw [h1,mul_left_comm,mul_inv_cancel, mul_one]
    · intro h; rw [h,mul_inv_rev,mul_left_comm,mul_inv_cancel,mul_one]
  simp only [eq,←AddChar.map_add_eq_mul]
  split
  · next h =>
      subst v
      rw [mul_inv_rev,Units.val_mul,Units.val_mul,mul_comm _ (q:ℂ)]
      congr 2
      ring
  · simp

/-- Exact complete affine correlation, including the degenerate term. -/
theorem kl_correlation (a c z : ZMod q) (d : (ZMod q)ˣ) :
    ∑ b, kl a b * conj (kl c ((↑d:ZMod q)*b+z)) =
      (q:ℂ) * kl (a-c*(↑d:ZMod q)) (-z*(↑(d⁻¹):ZMod q)) := by
  unfold kl
  simp_rw [map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp_rw [shifted_inner]
  simp

theorem kl_second_moment (a : ZMod q) :
    ∑ b, kl a b * conj (kl a b) = (q:ℂ) * (Nat.totient q:ℂ) := by
  have e := kl_correlation a a 0 1
  simpa [kl, ZMod.card_units_eq_totient] using e
end
end Erdos287.Scheme18Triple
