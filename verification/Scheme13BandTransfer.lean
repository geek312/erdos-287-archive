import verification.Scheme13JointDensity

/-! Transferring interval separation to coordinates known up to a
multiplicative band and one unit of discretization. -/
namespace Erdos287.Scheme13BandTransfer
open Filter Real Finset Scheme13IntervalIsolation Scheme13Coordinates Scheme13FamilyLimits
open Scheme13Fusion Scheme13JointBounds Scheme13JointDensity
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Band (P : ℕ → Prop) (u v : ℝ) :=
  ∀ n, P n → ∃ M : ℕ, n ≤ M ∧ ∃ x : ℝ, Interval M x ∧
    u*((n:ℝ)-1) ≤ x ∧ x ≤ v*n

def Separate (P : ℕ → Prop) (D : ℝ) :=
  ∀ r R : ℝ, 1/D < r → r < R → Isolation P r R

variable {P : ℕ → Prop} {B u v D r R a b : ℝ}

theorem separate (f : Reach B) (bp : 0 < B) (du : exp 1*B ≤ 1)
    (up : 0 < u) (uv : u ≤ v) (p : Band P u v) :
    Separate P (exp 1*B*u/v) := by
  intro r R hr hR
  have vp := up.trans_le uv
  have dp : 0 < exp 1*B*u/v := by positivity
  have rp := lt_trans (by positivity : 0 < 1/(exp 1*B*u/v)) hr
  have Rp := rp.trans hR
  have rl : 1 ≤ r := by
    refine le_trans ((le_div_iff₀ dp).mpr ?_) hr.le
    rw [one_mul,div_le_iff₀ vp,one_mul]
    exact (mul_le_of_le_one_left up.le du).trans uv
  have t : 1/(exp 1*B) < r*u/v := by
    rw [div_lt_div_iff₀ (by positivity) vp]
    rw [div_lt_iff₀ dp,← mul_div_assoc,lt_div_iff₀ vp] at hr
    linarith only [hr]
  obtain ⟨s,sl,su⟩ := exists_between t
  have sp := lt_trans (by positivity : 0 < 1/(exp 1*B)) sl
  have gap : 0 < r*u-s*v := sub_pos.mpr ((lt_div_iff₀ vp).mp su)
  obtain ⟨Z,h⟩ := joint f bp sl (show s < s+2*v*R/u by
    exact lt_add_of_pos_right _ (by positivity))
  obtain ⟨W,e⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (u/(r*u-s*v))))
  refine ⟨max (max Z W) 2,fun n hn m lo hi => ?_⟩
  rintro ⟨pn,pm⟩
  obtain ⟨M,nM,x,ix,lx,hx⟩ := p n pn
  obtain ⟨N,mN,y,iy,ly,hy⟩ := p m pm
  have nm : n ≤ m := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n) rl).trans lo
  have nn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have xp : 0 ≤ x := le_trans (mul_nonneg up.le (by linarith)) lx
  apply h M (by omega) N (by omega) x y ix iy
  · have c := (div_le_iff₀ gap).mp (e n (by omega))
    linarith only [ly,c,mul_le_mul_of_nonneg_left lo up.le,mul_le_mul_of_nonneg_left hx sp.le]
  · have c : u*n ≤ 2*x := by linarith only [lx,mul_le_mul_of_nonneg_left nn up.le]
    rw [add_mul]
    apply le_add_of_nonneg_of_le (mul_nonneg sp.le xp)
    rw [div_mul_eq_mul_div,le_div_iff₀ up]
    have z := hy.trans (mul_le_mul_of_nonneg_left hi vp.le)
    linarith only [mul_le_mul_of_nonneg_right z up.le,
      mul_le_mul_of_nonneg_left c (mul_nonneg vp.le Rp.le)]

theorem select (ha : 0 < a) (hb : 0 < b) (iso : Isolation P (1/b) (1/a)) :
    ∃ Z : ℕ, ∀ X : ℕ, ∃ Y : ℝ, 0 ≤ Y ∧ Y ≤ X ∧ Cut P 1 Z X a b Y := by
  obtain ⟨Z,h⟩ := iso
  refine ⟨Z,fun X => ?_⟩
  let V := insert 0 (occurs P X)
  have z : 0 ∈ V := mem_insert_self _ _
  let m := V.max' ⟨0,z⟩
  have hm : m ∈ V := V.max'_mem _
  have mx : m ≤ X := by
    rcases mem_insert.mp hm with t|t
    · rw [t]; omega
    · exact (mem_Icc.mp (mem_filter.mp t).1).2
  refine ⟨m,by positivity,by exact_mod_cast mx,fun n hn nz => ?_⟩
  have nm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m from V.le_max' _ (mem_insert_of_mem hn))
  rw [one_mul]
  refine ⟨nm,?_⟩
  by_contra! u
  have pm := (mem_filter.mp ((mem_insert.mp hm).resolve_left (by
    intro t; rw [t,Nat.cast_zero,mul_zero] at u; linarith))).2
  apply h n nz m _ _ ⟨(mem_filter.mp hn).2,pm⟩
  · rw [one_div,inv_mul_le_iff₀ hb]; exact u.2
  · rw [one_div,le_inv_mul_iff₀ ha]; exact u.1.le

theorem pack (p : Separate P D) (dp : 0 < D) (du : D ≤ 1) : Lower P D := by
  intro ε he
  let a := min (ε/10) (D/4)
  let b := D-a
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ D/4 := min_le_right _ _
  have h₂ : a ≤ ε/10 := min_le_left _ _
  have ab : a < b := by unfold b; linarith
  have hb := ha.trans ab
  have ub : b ≤ 1 := by unfold b; linarith
  have s := p (1/b) (1/a) (one_div_lt_one_div_of_lt hb (by unfold b; linarith))
    (one_div_lt_one_div_of_lt ha ab)
  obtain ⟨Z,cut⟩ := select ha hb s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*((Z:ℝ)+1)/ε)),eventually_gt_atTop 0] with X hx hp
  have xp : 0 < (X:ℝ) := by exact_mod_cast hp
  have z := (div_le_iff₀ he).mp hx
  obtain ⟨Y,yp,yx,c⟩ := cut X
  have v := Scheme13Widths.count ha.le hb.le yp zero_le_one (one_mul 1) c
  have k := individual ha.le hb.le ub yp (by linarith) zero_le_one le_rfl v
  refine Scheme13JointDensity.complement xp (k.trans ?_)
  unfold b
  linarith only [z,mul_le_mul_of_nonneg_right h₂ xp.le,mul_pos he xp]

theorem transfer (f : Reach B) (bp : 0 < B) (du : exp 1*B ≤ 1)
    (up : 0 < u) (uv : u ≤ v) (p : Band P u v) :
    Separate P (exp 1*B*u/v) ∧ Lower P (exp 1*B*u/v) := by
  have vp := up.trans_le uv
  have z := separate f bp du up uv p
  exact ⟨z,pack z (by positivity)
    ((div_le_one vp).mpr ((mul_le_of_le_one_left up.le du).trans uv))⟩


end
end Erdos287.Scheme13BandTransfer
