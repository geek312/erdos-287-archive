import Erdos287.Scheme18TripleConvolutionDispersion

namespace Erdos287.Scheme19Completion
open Finset Scheme18Triple
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 850000
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem scaled_character (k : ℕ) :
    ZMod.stdAddChar ((↑(n*k):ZMod (m*n))) = ZMod.stdAddChar (k:ZMod m) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ZMod.toCircle_natCast]
  congr 1
  push_cast
  field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast NeZero.ne n,show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m]

theorem crt_character (h : m.Coprime n) (a : ZMod (m*n)) :
    ZMod.stdAddChar a =
      ZMod.stdAddChar ((n:ZMod m)⁻¹ * (ZMod.chineseRemainder h a).1) *
      ZMod.stdAddChar ((m:ZMod n)⁻¹ * (ZMod.chineseRemainder h a).2) := by
  let e := ZMod.chineseRemainder h
  let x : ZMod m := (n:ZMod m)⁻¹ * (e a).1
  let y : ZMod n := (m:ZMod n)⁻¹ * (e a).2
  have eq : a = (↑(n*x.val):ZMod (m*n)) + ↑(m*y.val) := by
    apply e.injective
    rw [map_add,map_natCast,map_natCast]
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_mul,Prod.fst_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,
        ZMod.natCast_self,zero_mul,add_zero]
      rw [show (n:ZMod m)*x = (e a).1 by
        unfold x; rw [←mul_assoc,ZMod.coe_mul_inv_eq_one n h.symm,one_mul]]
    · simp only [Prod.snd_add,Prod.snd_mul,Prod.snd_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,
        ZMod.natCast_self,zero_mul,zero_add]
      rw [show (m:ZMod n)*y = (e a).2 by
        unfold y; rw [←mul_assoc,ZMod.coe_mul_inv_eq_one m h,one_mul]]
  have other (j : ℕ) :
      ZMod.stdAddChar ((↑(m*j):ZMod (m*n))) = ZMod.stdAddChar (j:ZMod n) := by
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ZMod.toCircle_natCast]
    congr 1
    push_cast
    field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast NeZero.ne n,show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m]
  change _ = ZMod.stdAddChar x * ZMod.stdAddChar y
  conv_lhs => rw [eq, AddChar.map_add_eq_mul,scaled_character,other,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

def twistL (h : m.Coprime n) (a : ZMod (m*n)) :=
  (n:ZMod m)⁻¹ * (ZMod.chineseRemainder h a).1

def twistR (h : m.Coprime n) (a : ZMod (m*n)) :=
  (m:ZMod n)⁻¹ * (ZMod.chineseRemainder h a).2

theorem kl_crt (h : m.Coprime n) (a b : ZMod (m*n)) :
    kl a b = kl (twistL h a) (twistL h b) * kl (twistR h a) (twistR h b) := by
  let e := ZMod.chineseRemainder h
  let U := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let F := fun u : (ZMod m)ˣ × (ZMod n)ˣ =>
    ZMod.stdAddChar (twistL h a * (↑u.1:ZMod m) + twistL h b * (↑(u.1⁻¹):ZMod m)) *
    ZMod.stdAddChar (twistR h a * (↑u.2:ZMod n) + twistR h b * (↑(u.2⁻¹):ZMod n))
  calc
    _ = ∑ u : (ZMod (m*n))ˣ, F (U u) := by
      apply sum_congr rfl
      intro u _
      rw [crt_character h]
      dsimp only [F,twistL,twistR]
      rw [map_add (ZMod.chineseRemainder h),map_mul (ZMod.chineseRemainder h),map_mul (ZMod.chineseRemainder h)]
      have iv : (U u)⁻¹ = U (u⁻¹) := (map_inv U u).symm
      have i1 : (↑((U u).1⁻¹):ZMod m) = (e ↑(u⁻¹)).1 :=
        congrArg (fun v => (↑v.1:ZMod m)) iv
      have i2 : (↑((U u).2⁻¹):ZMod n) = (e ↑(u⁻¹)).2 :=
        congrArg (fun v => (↑v.2:ZMod n)) iv
      rw [i1,i2,show (↑(U u).1:ZMod m) = (e u).1 from rfl,
        show (↑(U u).2:ZMod n) = (e u).2 from rfl]
      simp only [e,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,mul_add,mul_assoc]
    _ = ∑ u, F u := Equiv.sum_comp U.toEquiv F
    _ = _ := by rw [Fintype.sum_prod_type];simp only [F,kl,sum_mul,mul_sum]; rw [sum_comm]

theorem composite_gram (h : m.Coprime n) (a c : ZMod (m*n)) :
    ∑ b, kl a b * conj (kl c b) =
      (↑(m*n):ℂ) * (kl (twistL h (a-c)) 0 * kl (twistR h (a-c)) 0) := by
  simpa [kl_crt h (a-c) 0,show twistL h 0 = 0 by simp [twistL],
    show twistR h 0 = 0 by simp [twistR]] using kl_correlation a c 0 1
end
end Erdos287.Scheme19Completion
