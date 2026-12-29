import Erdos287.Scheme15GridProfiles
import Erdos287.Scheme14FiveLayout
import Erdos287.Scheme14NineGrid

/-! The consecutive layouts retain both site bounds. Their slopes and the
proof of injectivity continue to use the product of all sites. -/
namespace Erdos287.Scheme15Grid
open Finset
open Scheme12ExplicitFar (tower)
open Scheme14FiveCRT (ArrayData)
open private five_dist five_limit from Erdos287.Scheme14FiveLayout
noncomputable section

open Scheme12ExplicitFar Scheme14FiveProfile in
open Scheme13SparseLayouts (Good) in
private theorem five_pack {n Δ L : ℕ} (np : 0 < n) (dp : 4 ≤ Δ)
    (A : ArrayData x n (2*Δ) L)
    (sb : 2^256 * L ≤ tower 3510)
    (lim : (∏ z : Fin 5 × Fin n, A.site z.1 z.2) ≤ tower 4382) :
    ∃ F : Layout 1 n, Good F ∧ F.U ≤ tower 4382 ∧ 2^256 * F.D ≤ tower 3510 := by
  let V (z : Fin 5 × Fin n) := A.site z.1 z.2
  let U := ∏ z, V z
  have hp : 0 < Δ := by omega
  have up : 0 < U := prod_pos fun _ _ => (A.bounds _ _).1
  have dv (g : Fin 5) (i : Fin n) : A.site g i ∣ U :=
    dvd_prod_of_mem V (mem_univ (g,i))
  have bound (g : Fin 5) (i : Fin n) : A.site g i ≤ U := Nat.le_of_dvd up (dv g i)
  have sub : Δ ≤ U := by
    let i : Fin n := ⟨0,np⟩
    have d := (A.spec 0 1 (by decide) i i).2.1
    rw [show x 1-x 0 = 1 by decide,one_mul] at d
    have ub := bound 1 i
    omega
  let F : Layout 1 n := {
    site := A.site
    Δ := Δ
    U := U
    D := min U L
    step_pos := hp
    scale_pos := up
    site_bound := fun g i => ⟨(A.bounds _ _).1,le_min (bound _ _) (A.bounds _ _).2⟩
    site_dvd := fun g i => dvd_mul_of_dvd_left (dv _ _) _
    spacing := by
      intro g h gh i j
      dsimp only
      rw [five_dist]
      exact A.spec g h gh i j }
  refine ⟨F,⟨min_le_left _ _,sub,dp.trans sub,lim.trans (five_limit (by decide : 4382 ≤ 5262)),?_⟩,lim,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans sb⟩
  have id (g : Fin 5) (i : Fin n) : F.site g i * F.slope g i = F.U*F.Δ :=
    Nat.mul_div_cancel' (F.site_dvd g i)
  rintro ⟨g,i⟩ ⟨h,j⟩ eq
  change F.slope g i = F.slope h j at eq
  have sp : 0 < F.slope g i :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos F.scale_pos F.step_pos).trans_eq (id g i).symm)
  have same : A.site g i = A.site h j := by
    change F.site g i = F.site h j
    apply Nat.eq_of_mul_eq_mul_right sp
    rw [id,eq,id]
  have gh : g = h := le_antisymm (le_of_not_gt fun e =>
    (A.acrossRows _ _ e j i).ne same.symm)
    (le_of_not_gt fun e => (A.acrossRows _ _ e i j).ne same)
  subst h
  rw [(A.withinRow _).injective same]

open Scheme12ExplicitFar in
open Scheme12SparseGrid (m) in
open Scheme13SparseLayouts (Good) in
theorem five_layout :
    ∃ F : Layout 1 m, Good F ∧ F.U ≤ tower 4382 ∧ 2^256 * F.D ≤ tower 3510 := by
  obtain ⟨_,_,dp,sb,A,lim⟩ := five_array
  exact five_pack (pow_pos (by decide) _) dp A sb lim

open Scheme14NineGrid in
private theorem nine_pack {n δ L : ℕ} (np : 0 < n) (dp : 4 ≤ δ)
    (x : ArrayData position n (2*δ) L)
    (sb : 2^256 * L ≤ tower 18346)
    (lim : (∏ z : Fin 9 × Fin n, x.site z.1 z.2) ≤ tower 22849) :
    ∃ F : Layout n, Good F ∧ F.U ≤ tower 22849 ∧ 2^256 * F.D ≤ tower 18346 := by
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
  have hl := tower_mono (by decide : 22849 ≤ 24000)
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

open Scheme14NineGrid in
theorem nine_layout :
    ∃ F : Layout m, Good F ∧ F.U ≤ tower 22849 ∧ 2^256 * F.D ≤ tower 18346 := by
  obtain ⟨_,_,dp,sb,A,lim⟩ := nine_array
  exact nine_pack (pow_pos (by decide) _) dp A sb lim

end
end Erdos287.Scheme15Grid
