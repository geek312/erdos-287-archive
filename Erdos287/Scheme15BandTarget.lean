import Erdos287.Scheme15BandGrid

/-! A grid with spacing 1/D supplies a representative of every residue
inside a short interval. The numerator can be chosen nonnegative. -/
namespace Erdos287.Scheme15Band
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1500000

theorem fill_grid {p W D : ℕ} {a : ℝ} (hp : p.Prime) (wp : W≤p)
    (b : Base W) (large : p^2 ≤ D) (nd : ¬p∣D)
    (room : a ≤ 2*κ W) (g : Grid W D a) : Fill p W := by
  have : Fact p.Prime := ⟨hp⟩
  have dp := (pow_pos hp.pos 2).trans_le large
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have dr : 0<(D:ℝ) := by positivity
  have kp := b.2.1
  have big : (p:ℝ) ≤ κ W*D := by
    have l := b.2.2.2.2.1
    have u := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr wp) kp.le
    have z : (p:ℝ)^2 ≤ D := by exact_mod_cast large
    nlinarith only [pp,mul_le_mul_of_nonneg_left z kp.le,
      mul_le_mul_of_nonneg_right (l.trans u) pp.le]
  intro x
  let m := ⌈2*κ W*D⌉₊
  let t := ((D:ZMod p)*x-(m:ZMod p)).val
  let ξ := ((m+t:ℕ):ℚ)/D
  have eq : (D:ℚ)*ξ=(m+t:ℕ) := mul_div_cancel₀ _ (by positivity)
  have den : ξ.den ∣ D := (grid dp).mpr
    ⟨((m+t:ℕ):ℤ),by simpa only [Int.cast_natCast] using eq⟩
  have re : (ξ:ℝ) = ((m:ℝ)+t)/D := by unfold ξ;push_cast;rfl
  have lo : a ≤ (ξ:ℝ) := by
    rw [re,le_div_iff₀ dr]
    exact (mul_le_mul_of_nonneg_right room dr.le).trans
      ((Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hi : (ξ:ℝ) ≤ 8*κ W := by
    rw [re,div_le_iff₀ dr]
    have ub : (m:ℝ)<2*κ W*D+1 := Nat.ceil_lt_add_one (by positivity)
    have tt : (t:ℝ)<p := by exact_mod_cast (ZMod.val_lt ((D:ZMod p)*x-(m:ZMod p)))
    have l : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    linarith only [big,ub,tt,l]
  obtain ⟨S,sz,exactSum⟩ := g ξ den lo hi
  obtain ⟨r,c,e⟩ := weighted_row hp (t:=1) one_pos dp (fun j hj => (sz j hj).2.2)
    (fun j hj v => nd (v.trans (sz j hj).2.2))
  have st : sites 1 S = S := by simp [sites]
  rw [st,one_mul,exactSum,eq] at c
  have ct : m+t = r := by exact_mod_cast c
  rw [← ct,Nat.cast_add,show (t:ZMod p)=(D:ZMod p)*x-(m:ZMod p) from ZMod.natCast_zmod_val _,
    add_sub_cancel] at e
  refine ⟨S,?_,mul_left_cancel₀ (show (D:ZMod p)≠0 by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact nd) e.symm⟩
  intro j hj
  exact ⟨by exact_mod_cast (sz j hj).1,by exact_mod_cast (sz j hj).2.1⟩

end
end Erdos287.Scheme15Band
