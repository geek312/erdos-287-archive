import Erdos287.Scheme13ClosedGRHFar
import Erdos287.Scheme15GridHeight

/-! A sparse layout with two separate height controls. The slope numerator
uses all twelve rows. Only a single site enters the cofactor threshold. -/
namespace Erdos287.Scheme15Far
open Finset Scheme12SparseGrid Scheme12ExplicitFar Scheme12FarAssembly
open Scheme13SparseCRT Scheme13SparseLayouts
open private base_bound from Erdos287.Scheme12SparseGrid
open private close4 from Erdos287.Scheme13SparseLayouts
noncomputable section

private theorem height_of {z e h r c x n : ℕ} (hr : n = 2^r) (hs : x = h+3+r)
    (slack : 12*256 ≤ 2^h) (hz : z ≤ 2^c)
    (ha : 12*n*(1+e*c) < 2^x) : 2^256*(2*z^e) ≤ tower h := by
  refine Scheme15Grid.compressed_site_height hr hs (by decide) slack ha ?_
  rw [pow_add,pow_one,Nat.mul_comm e,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)

private theorem enough {h : ℕ} (hh : 12 ≤ h) : 12*256 ≤ 2^h :=
  (show 12*256 ≤ (2:ℕ)^12 by decide).trans (Nat.pow_le_pow_right (by decide) hh)

theorem site_height : 2^256*(2*(b+T*Y)^E) ≤ tower 4389 :=
  @height_of (b+T*Y) E 4389 870 (2*(b*Y+1)+Nat.clog 2 (Y+1)) 5262 m rfl (by decide)
    (enough (h:=4389) (by decide))
    (base_bound (Y:=Y) lcm_lower (Erdos287GapTheory.lcmUpto_le_four_pow (b*Y+1)))
    height_bound.2

private theorem step_lower {t : ℕ} (tp : 0 < t) (b j R : ℕ) (h : R=(2*b+10001)*(j+1)) :
    4 ≤ t*R := by
  subst R
  exact ((show 4 ≤ 2*b+10001 by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))).trans (Nat.le_mul_of_pos_left _ tp)

variable {n Δ H : ℕ}

theorem restrict_sites (x : ArrayData n Δ H) (np : 0 < n) (dp : 4 ≤ Δ)
    (lim : (∏ z : Fin 12 × Fin n, x.site z.1 z.2) ≤ tower 5262) (a : Fin 5) :
    ∃ F : Layout (spacing a) n, Good F ∧ 0 < F.D ∧ F.D ≤ H := by
  let V (z : Fin 12 × Fin n) := x.site z.1 z.2
  let U := ∏ z, V z
  have hp : 0 < Δ := by omega
  have up : 0 < U := prod_pos fun _ _ => (x.bounds _ _).1
  have dv (g : Fin 12) (i : Fin n) : x.site g i ∣ U :=
    dvd_prod_of_mem V (mem_univ (g,i))
  have bound (g : Fin 12) (i : Fin n) : x.site g i ≤ U := Nat.le_of_dvd up (dv g i)
  have sub : Δ ≤ U := by
    let i : Fin n := ⟨0,np⟩
    have h := (x.spec 0 1 (by decide) i i).2.1
    rw [show position 1-position 0 = 2 by decide +kernel] at h
    exact close4 h ((Nat.sub_le _ _).trans (bound _ _))
  have mono : StrictMono (row a) := fun g h gh => (row_profile a).1 g h gh
  let F : Layout (spacing a) n := {
    site := fun g i => x.site (row a g) i
    Δ := Δ
    U := U
    D := min U H
    step_pos := hp
    scale_pos := up
    site_bound := fun g i => ⟨(x.bounds _ _).1,le_min (bound _ _) (x.bounds _ _).2⟩
    site_dvd := fun g i => dvd_mul_of_dvd_left (dv _ _) _
    spacing := by
      intro g h gh i j
      have r := x.spec _ _ (mono (show g < h from gh)) i j
      rw [row_identity,row_identity] at r
      exact r }
  have hpD := lt_of_lt_of_le (x.bounds 0 ⟨0,np⟩).1 (x.bounds 0 ⟨0,np⟩).2
  refine ⟨F,⟨min_le_left _ _,sub,dp.trans sub,lim,?_⟩,lt_min up hpD,min_le_right _ _⟩
  have id (g : Fin 5) (i : Fin n) : F.site g i * F.slope g i = F.U*F.Δ :=
    Nat.mul_div_cancel' (F.site_dvd g i)
  rintro ⟨g,i⟩ ⟨h,j⟩ eq
  change F.slope g i = F.slope h j at eq
  have sp : 0 < F.slope g i := Nat.pos_of_mul_pos_left ((Nat.mul_pos F.scale_pos F.step_pos).trans_eq (id g i).symm)
  have same : x.site (row a g) i = x.site (row a h) j := by
    change F.site g i = F.site h j
    apply Nat.eq_of_mul_eq_mul_right sp
    rw [id,eq,id]
  have gh : g = h := le_antisymm (le_of_not_gt fun e =>
    (x.acrossRows _ _ (mono e) j i).ne same.symm)
    (le_of_not_gt fun e => (x.acrossRows _ _ (mono e) i j).ne same)
  subst h
  rw [(x.withinRow _).injective same]

theorem layout_for {d : ℕ} (hd : selected d) :
    ∃ F : Layout d m, Good F ∧ 0 < F.D ∧ 2^256*F.D ≤ tower 4389 := by
  obtain ⟨x,lim,_⟩ := sparse_layouts
  obtain ⟨a,rfl⟩ := index_of_selected hd
  have tp : 0 < T := Nat.lcmUpto_pos _
  have mp : 0 < m := pow_pos (by decide) _
  obtain ⟨F,hF,hp,hb⟩ := restrict_sites (n:=m) (Δ:=T*P) (H:=2*(b+T*Y)^E) x mp (step_lower tp b J P rfl) lim a
  exact ⟨F,hF,hp,(Nat.mul_le_mul_left _ hb).trans site_height⟩

end
end Erdos287.Scheme15Far
