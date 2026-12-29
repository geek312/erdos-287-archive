import Erdos287.Scheme19CRT

namespace Erdos287.Scheme19Completion
open Finset Real Scheme18Triple
noncomputable section
set_option maxHeartbeats 950000
variable {q : ℕ} [NeZero q]

theorem chord_identity (x : ℝ) :
    ‖1 - Complex.exp (2*(x:ℂ)*Complex.I)‖ = 2*|Real.sin x| := by
  have h := congrArg norm (Complex.two_sin (x:ℂ))
  rw [←Complex.ofReal_sin,norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num,
    norm_mul,Complex.norm_I,mul_one] at h
  rw [h]
  conv_rhs =>
    rw [←one_mul ‖_ - _‖,←Complex.norm_exp_ofReal_mul_I x,←norm_mul,mul_sub,
      ←Complex.exp_add,←Complex.exp_add]
  rw [show (x:ℂ)*Complex.I + -↑x*Complex.I = 0 by ring,Complex.exp_zero,
    show (x:ℂ)*Complex.I+↑x*Complex.I = 2*(x:ℂ)*Complex.I by ring]

def freq (r : ZMod q) : ℕ := min r.val (-r).val

omit [NeZero q] in
theorem freq_pos {r : ZMod q} (hr : r ≠ 0) : 0 < freq r :=
  lt_min (ZMod.val_pos.mpr hr) (ZMod.val_pos.mpr (neg_ne_zero.mpr hr))

theorem phase_chord {r : ZMod q} (hr : r ≠ 0) :
    4*(freq r:ℝ)/q ≤ ‖1-ZMod.stdAddChar r‖ := by
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let x := Real.pi*r.val/q
  have xl : 0 ≤ x := by unfold x;positivity
  have xu : x ≤ Real.pi := (div_le_iff₀ qp).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r.val_lt.le) Real.pi_pos.le)
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    show 2*(Real.pi:ℂ)*Complex.I*r.val/q = 2*(x:ℂ)*Complex.I by unfold x;push_cast;ring,
    chord_identity]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
  rcases le_total x (Real.pi/2) with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_le_sin xl h) (by norm_num : (0:ℝ) ≤ 2))
    rw [show 2*(2/Real.pi*x) = 4*r.val/(q:ℝ) by unfold x;field_simp;ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (by norm_num)) qp.le
  · have y := Real.mul_le_sin (sub_nonneg.mpr xu) (by linarith : Real.pi-x ≤ Real.pi/2)
    rw [sin_pi_sub] at y
    apply le_trans _ (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2))
    have eq : ((-r).val:ℝ) = q - (r.val:ℝ) := by
      let : NeZero r := ⟨hr⟩
      rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub r.val_lt.le]
    rw [show 2*(2/Real.pi*(Real.pi-x)) = 4*((-r).val:ℝ)/q by
          rw [eq];unfold x;field_simp;ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) (by norm_num)) qp.le

def intervalMode (L : ZMod q) (H : ℕ) (r : ZMod q) :=
  ∑ j ∈ range H, ZMod.stdAddChar (r*(L+(j:ZMod q)))

theorem char_norm (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 :=
  Circle.norm_coe _

theorem interval_geom (L : ZMod q) (H : ℕ) (r : ZMod q) :
    intervalMode L H r * (1-ZMod.stdAddChar r) =
    ZMod.stdAddChar (r*L) * (1 - (ZMod.stdAddChar r)^H) := by
  unfold intervalMode
  have e (j : ℕ) : ZMod.stdAddChar (r*(j:ZMod q)) = ZMod.stdAddChar r ^ j := by
    rw [mul_comm,←nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  simp_rw [mul_add,AddChar.map_add_eq_mul,e,←mul_sum,mul_assoc,geom_sum_mul_neg]

theorem interval_mode_bound (L : ZMod q) (H : ℕ) {r : ZMod q} (hr : r ≠ 0) :
    ‖intervalMode L H r‖ ≤ min (H:ℝ) ((q:ℝ)/(2*freq r)) := by
  refine le_min ((norm_sum_le _ _).trans (by simp)) ?_
  have h := congrArg norm (interval_geom L H r)
  rw [norm_mul,norm_mul,char_norm,one_mul] at h
  have v := (mul_le_mul_of_nonneg_left (phase_chord hr)
    (norm_nonneg (intervalMode L H r))).trans (h.le.trans (norm_sub_le _ _))
  rw [norm_one,norm_pow,char_norm,one_pow,←mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q) : (0:ℝ) < q)] at v
  have fp := freq_pos hr
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (Nat.cast_pos.mpr fp))]
  linarith
end
end Erdos287.Scheme19Completion
