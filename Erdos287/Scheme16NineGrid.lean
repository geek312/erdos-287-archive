import Erdos287.Scheme16NineGridProfile

namespace Erdos287.Scheme16NineGrid
open Finset Scheme14FiveCRT
open Scheme12ExplicitFar (tower)
open Scheme14NineGrid (position Layout Good tower_mono)
noncomputable section

private theorem nine_pack {n δ L : ℕ} (np : 0 < n) (dp : 4 ≤ δ)
    (x : ArrayData position n (2*δ) L)
    (sb : 2^256 * L ≤ tower 14382)
    (lim : (∏ z : Fin 9 × Fin n, x.site z.1 z.2) ≤ tower 17966) :
    ∃ F : Layout n, Good F ∧ F.U ≤ tower 17966 ∧ 2^256 * F.D ≤ tower 14382 := by
  let V (z : Fin 9 × Fin n) := x.site z.1 z.2
  let U := ∏ z, V z
  have hp : 0 < 2*δ := by omega
  have up : 0 < U := prod_pos fun _ _ => (x.bounds _ _).1
  have dv (g : Fin 9) (i : Fin n) : x.site g i ∣ U :=
    dvd_prod_of_mem V (mem_univ (g,i))
  have bound (g : Fin 9) (i : Fin n) : x.site g i ≤ U := Nat.le_of_dvd up (dv g i)
  have sub : 2*δ ≤ U := by
    let i : Fin n := ⟨0,np⟩
    have h := (x.spec 0 2 (by decide) i i).2.1
    rw [show position 2-position 0 = 2 by decide +kernel] at h
    have hq := (Nat.sub_le (x.site 2 i) (x.site 0 i)).trans (bound _ _)
    omega
  let F : Layout n := {
    site := x.site
    Δ := 2*δ
    U := U
    D := min U L
    step_pos := hp
    scale_pos := up
    site_bound := fun g i => ⟨(x.bounds _ _).1,le_min (bound _ _) (x.bounds _ _).2⟩
    site_dvd := fun g i => dvd_mul_of_dvd_left (dv _ _) _
    spacing := fun g h gh i j => x.spec g h gh i j }
  have hl := tower_mono (by decide : 17966 ≤ 24000)
  refine ⟨F,⟨min_le_left _ _,sub,(by omega : 4 ≤ U),lim.trans hl,?_⟩,lim,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans sb⟩
  have id (g : Fin 9) (i : Fin n) : F.site g i * F.slope g i = F.U*F.Δ :=
    Nat.mul_div_cancel' (F.site_dvd g i)
  rintro ⟨g,i⟩ ⟨h,j⟩ eq
  change F.slope g i = F.slope h j at eq
  have sp : 0 < F.slope g i :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos F.scale_pos F.step_pos).trans_eq (id g i).symm)
  have same : x.site g i = x.site h j := by
    change F.site g i = F.site h j
    apply Nat.eq_of_mul_eq_mul_right sp
    rw [id,eq,id]
  have gh : g = h := le_antisymm (le_of_not_gt fun e =>
    (x.acrossRows _ _ e j i).ne same.symm)
    (le_of_not_gt fun e => (x.acrossRows _ _ e i j).ne same)
  subst h
  rw [(x.withinRow _).injective same]


theorem nine_layout :
    ∃ F : Layout m, Good F ∧ F.U ≤ tower 17966 ∧ 2^256 * F.D ≤ tower 14382 := by
  obtain ⟨_,_,dp,sb,A,lim⟩ := nine_array
  exact nine_pack (pow_pos (by decide) _) dp A sb lim

end
end Erdos287.Scheme16NineGrid
