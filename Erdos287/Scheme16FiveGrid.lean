import Erdos287.Scheme16FiveGridBounds
import Erdos287.Scheme14FiveLayout

/-! Each spacing receives its own complete layout. No rows of another
layout enter either the common product or the site threshold. -/
namespace Erdos287.Scheme16FiveGrid
open Finset Scheme12ExplicitFar
open Scheme14FiveCRT (ArrayData)
open Scheme13SparseLayouts (Good)
open private five_limit from Erdos287.Scheme14FiveLayout
noncomputable section

private theorem pack {d m Δ L u v : ℕ} (np : 0 < m) (dp : 4 ≤ Δ)
    (A : ArrayData (position d) m (2*Δ) L)
    (sb : 2^256 * L ≤ tower u)
    (lim : (∏ z : Fin 5 × Fin m, A.site z.1 z.2) ≤ tower v) (upper : v ≤ 5262) :
    ∃ F : Layout d m, Good F ∧ F.U ≤ tower v ∧ 2^256 * F.D ≤ tower u := by
  let V (z : Fin 5 × Fin m) := A.site z.1 z.2
  let U := ∏ z, V z
  have hp : 0 < Δ := by omega
  have up : 0 < U := prod_pos fun _ _ => (A.bounds _ _).1
  have dv (g : Fin 5) (i : Fin m) : A.site g i ∣ U :=
    dvd_prod_of_mem V (mem_univ (g,i))
  have bound (g : Fin 5) (i : Fin m) : A.site g i ≤ U := Nat.le_of_dvd up (dv g i)
  have sub : Δ ≤ U := by
    let i : Fin m := ⟨0,np⟩
    have w := (A.spec 0 1 (by decide) i i).2.1
    rw [show position d 1 - position d 0 = 1 from rfl,one_mul] at w
    have ub := bound 1 i
    omega
  let F : Layout d m := {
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
      rw [dist]
      exact A.spec g h gh i j }
  refine ⟨F,⟨min_le_left _ _,sub,dp.trans sub,lim.trans (five_limit upper),?_⟩,
    lim,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans sb⟩
  have id (g : Fin 5) (i : Fin m) : F.site g i * F.slope g i = F.U*F.Δ :=
    Nat.mul_div_cancel' (F.site_dvd g i)
  rintro ⟨g,i⟩ ⟨k,j⟩ eq
  change F.slope g i = F.slope k j at eq
  have sp : 0 < F.slope g i :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos F.scale_pos F.step_pos).trans_eq (id g i).symm)
  have same : A.site g i = A.site k j := by
    change F.site g i = F.site k j
    apply Nat.eq_of_mul_eq_mul_right sp
    rw [id,eq,id]
  have gh : g = k := le_antisymm (le_of_not_gt fun e =>
    (A.acrossRows _ _ e j i).ne same.symm)
    (le_of_not_gt fun e => (A.acrossRows _ _ e i j).ne same)
  subst k
  rw [(A.withinRow _).injective same]

theorem exact_layout {d : ℕ} (hd : d=1 ∨ selected d) :
    ∃ F : Layout d (2^525), Good F ∧ F.U ≤ tower (H d) ∧ 2^256 * F.D ≤ tower (h d) := by
  obtain ⟨_,_,dp,sb,A,lim⟩ := array hd
  have hl := (budget hd).2.2.2.2.1
  exact pack (pow_pos (by decide) _) dp A sb lim (hl.trans (by decide))

theorem layouts {d : ℕ} (hd : d=1 ∨ selected d) :
    ∃ F : Layout d (2^525), Good F ∧ F.U ≤ tower 2659 ∧ 2^256 * F.D ≤ tower 2131 := by
  obtain ⟨F,good,ul,dl⟩ := exact_layout hd
  obtain ⟨hu,hl⟩ := (budget hd).2.2.2.2
  exact ⟨F,good,ul.trans (five_limit hu),dl.trans (five_limit hl)⟩

theorem consecutive :
    ∃ F : Layout 1 (2^525), Good F ∧ F.U ≤ tower 2656 ∧ 2^256 * F.D ≤ tower 2128 := by
  simpa only [show H 1 = 2656 by decide,show h 1 = 2128 by decide] using exact_layout (d:=1) (.inl rfl)

end
end Erdos287.Scheme16FiveGrid

