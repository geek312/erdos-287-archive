import Erdos287.Scheme14NineGridProfile

/-! Combine the finite ordinate certificate with the simultaneous
translation, then use the product of all sites to define the slopes. -/
namespace Erdos287.Scheme14NineGrid
open Finset Scheme14FiveCRT
open Scheme12ExplicitFar (tower)
noncomputable section

theorem tower_mono {h k : ℕ} (le : h ≤ k) : tower h ≤ tower k :=
  Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.pow_le_pow_right (by decide) le)

theorem of_array {n δ L : ℕ} (np : 0 < n) (dp : 4 ≤ δ)
    (x : ArrayData position n (2*δ) L)
    (lim : (∏ z : Fin 9 × Fin n, x.site z.1 z.2) ≤ tower 22849) :
    ∃ F : Layout n, Good F ∧ F.U ≤ tower 22849 := by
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
    D := U
    step_pos := hp
    scale_pos := up
    site_bound := fun g i => ⟨(x.bounds _ _).1,bound _ _⟩
    site_dvd := fun g i => dvd_mul_of_dvd_left (dv _ _) _
    spacing := fun g h gh i j => x.spec g h gh i j }
  have hl := tower_mono (by decide : 22849 ≤ 24000)
  refine ⟨F,⟨le_rfl,sub,(by omega : 4 ≤ U),lim.trans hl,?_⟩,lim⟩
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

theorem grid_tight : ∃ F : Layout m, Good F ∧ F.U ≤ tower 22849 := by
  obtain ⟨_,_,dp,x,lim⟩ := array
  exact of_array (by decide +kernel) dp x lim

theorem grid : ∃ F : Layout m, Good F := by
  obtain ⟨F,h,_⟩ := grid_tight
  exact ⟨F,h⟩

end
end Erdos287.Scheme14NineGrid
