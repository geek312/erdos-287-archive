import Erdos287.Scheme16MultiGrid

/-! A prime correction avoids the pullback of every forbidden label. -/
namespace Erdos287.Scheme16Multi
open Real Finset Filter Scheme14 Scheme14Digit Scheme14Completion Scheme15Completion Scheme15Band
noncomputable section
set_option maxHeartbeats 1800000

variable {k W D r : ℕ} {a : ℝ}

theorem free_lift_prime (g : FreeGrid k W D a) (dp : 0<D) (baseD : Nat.lcmUpto (cut W) ∣ D)
    (wp : 0<W) (hr : r.Prime) (nd : ¬r∣D) (short : (W:ℝ)/r ≤ cut W)
    (fill : FreeFill k r ((W:ℝ)/r)) : FreeGrid k W (r*D) (a+2/r) := by
  have : Fact r.Prime := ⟨hr⟩
  have rp := hr.pos
  have rr : 0 < (r:ℝ) := by positivity
  have ww : 0 < (W:ℝ) := by positivity
  intro F small ξ d xl xh
  obtain ⟨m,hm⟩ := (grid (Nat.mul_pos rp dp)).mp d
  have nz : (D : ZMod r) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact nd
  obtain ⟨U,mem,ev,du⟩ := fill (pull r F) (pull_card small _) ((m:ZMod r)/D)
  have info (j) (hj : j ∈ U) :
      0<j ∧ j≤cut W ∧ W<2*(r*j) ∧ r*j<W := by
    obtain ⟨l,u⟩ := mem j hj
    have jp : 0 < (j:ℝ) := by linarith only [l,div_pos ww rr]
    rw [div_lt_iff₀ rr,mul_assoc,mul_comm (j:ℝ)] at l
    have v := (lt_div_iff₀ rr).mp u
    rw [mul_comm] at v
    exact ⟨Nat.cast_pos.mp jp,by exact_mod_cast u.le.trans short,by exact_mod_cast l,
      by exact_mod_cast v⟩
  have dv (j) (hj : j ∈ U) : j ∣ D :=
    (member_lcm (info j hj).1 (info j hj).2.1).trans baseD
  obtain ⟨w,hw,eq⟩ := weighted_row hr rp dp dv (fun j hj e => nd (e.trans (dv j hj)))
  rw [ev,mul_div_cancel₀ _ nz] at eq
  have congr : (r:ℤ) ∣ m-w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,eq,sub_self]
  obtain ⟨k,hk⟩ := congr
  let T := sites r U
  have dec : (ξ-mass T).den ∣ D := by
    refine (grid dp).mpr ⟨k,?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne_zero : (r:ℚ) ≠ 0)
    rw [← mul_assoc,← Nat.cast_mul,mul_sub,hm,show ((r*D:ℕ):ℚ)*mass T=w from hw]
    exact_mod_cast hk
  have cost : (mass T:ℝ) ≤ 2/r := by
    have sz : (T.card:ℝ) ≤ (W:ℝ)/r := by
      have sub : U ⊆ Ioc 0 ⌊(W:ℝ)/r⌋₊ := fun j hj =>
        mem_Ioc.mpr ⟨(info j hj).1,Nat.le_floor (mem _ hj).2.le⟩
      have b := (show T.card ≤ U.card from card_image_le).trans (card_le_card sub)
      rw [Nat.card_Ioc,Nat.sub_zero] at b
      exact (Nat.cast_le.mpr b).trans (Nat.floor_le (by positivity))
    rw [cast_mass]
    calc
      _ ≤ ∑ _ ∈ T, (2:ℝ)/W := by
        apply sum_le_sum
        intro n hn
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
        have v : (W:ℝ)<2*↑(r*j:ℕ) := by exact_mod_cast (info j hj).2.2.1
        rw [div_le_div_iff₀ (by have := (info j hj).1; positivity) ww]
        linarith only [v]
      _ = (T.card:ℝ)*(2/W) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((W:ℝ)/r)*(2/W) := mul_le_mul_of_nonneg_right sz (by positivity)
      _ = _ := by field_simp
  have nn : 0 ≤ (mass T:ℝ) := by rw [cast_mass]; exact sum_nonneg (fun _ _ => by positivity)
  obtain ⟨S,sd,es,ds⟩ := g F small _ dec (by rw [Rat.cast_sub];linarith) (by rw [Rat.cast_sub];linarith)
  have dis : Disjoint T S := by
    refine disjoint_left.mpr ?_
    intro n hn sn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact nd ((dvd_mul_right _ _).trans (sd _ sn).2.2)
  refine ⟨T ∪ S,?_,?_,disjoint_union_left.mpr ⟨pull_disjoint rp du,ds⟩⟩
  · intro n hn
    rcases mem_union.mp hn with u|u
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp u
      exact ⟨(info j hj).2.2.1,(info j hj).2.2.2,Nat.mul_dvd_mul_left _ (dv j hj)⟩
    exact ⟨(sd n u).1,(sd n u).2.1,(sd n u).2.2.trans (dvd_mul_left _ _)⟩
  rw [show mass (T ∪ S) = mass T + mass S from sum_union dis,es,add_sub_cancel]


theorem free_fill_grid {k p W D : ℕ} {a : ℝ} (hp : p.Prime) (wp : W≤p)
    (b : Base W) (large : p^2 ≤ D) (nd : ¬p∣D)
    (room : a ≤ 2*κ W) (g : FreeGrid k W D a) : FreeFill k p W := by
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
  intro F small x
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
  obtain ⟨S,sz,exactSum,ds⟩ := g F small ξ den lo hi
  obtain ⟨r,c,e⟩ := weighted_row hp (t:=1) one_pos dp (fun j hj => (sz j hj).2.2)
    (fun j hj v => nd (v.trans (sz j hj).2.2))
  have st : sites 1 S = S := by simp [sites]
  rw [st,one_mul,exactSum,eq] at c
  have ct : m+t = r := by exact_mod_cast c
  rw [← ct,Nat.cast_add,show (t:ZMod p)=(D:ZMod p)*x-(m:ZMod p) from ZMod.natCast_zmod_val _,
    add_sub_cancel] at e
  refine ⟨S,?_,mul_left_cancel₀ (show (D:ZMod p)≠0 by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact nd) e.symm,ds⟩
  intro j hj
  exact ⟨by exact_mod_cast (sz j hj).1,by exact_mod_cast (sz j hj).2.1⟩

end
end Erdos287.Scheme16Multi
