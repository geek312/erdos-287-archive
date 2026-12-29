import Erdos287.Scheme14FiveProfile
import Erdos287.Scheme13SparseLayouts

/-! Reuse the sparse layout at spacing one, whose abscissae are
0, 2, 4, 6, 8. The product of the translated sites is the common multiple. -/
namespace Erdos287.Scheme14
open Finset Scheme12ExplicitFar Scheme14FiveProfile
open Scheme14FiveCRT (ArrayData)
open Scheme12SparseGrid (m)
open Scheme13SparseLayouts (Good)
noncomputable section

private theorem five_dist (g h : Fin 5) (Δ : ℕ) :
    (pos 1 h - pos 1 g)*Δ = (x h - x g)*(2*Δ) := by
  have id : ∀ i : Fin 5, pos 1 i = 2*x i := by decide +kernel
  rw [id,id,← Nat.mul_sub]
  ring

private theorem five_limit {u v : ℕ} (h : u ≤ v) : tower u ≤ tower v := by
  unfold tower
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide) h)

private theorem five_pack {n Δ L : ℕ} (np : 0 < n) (dp : 4 ≤ Δ)
    (A : ArrayData x n (2*Δ) L)
    (lim : (∏ z : Fin 5 × Fin n, A.site z.1 z.2) ≤ tower 4382) :
    ∃ F : Layout 1 n, Good F ∧ F.U ≤ tower 4382 := by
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
    D := U
    step_pos := hp
    scale_pos := up
    site_bound := fun g i => ⟨(A.bounds _ _).1,bound _ _⟩
    site_dvd := fun g i => dvd_mul_of_dvd_left (dv _ _) _
    spacing := by
      intro g h gh i j
      dsimp only
      rw [five_dist]
      exact A.spec g h gh i j }
  refine ⟨F,⟨le_rfl,sub,dp.trans sub,lim.trans (five_limit (by decide : 4382 ≤ 5262)),?_⟩,lim⟩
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

theorem five_layout :
    ∃ F : Layout 1 m, Good F ∧ F.U ≤ tower 4382 := by
  obtain ⟨_,_,dp,A,lim⟩ := five_array
  exact five_pack (by decide +kernel) dp A lim

end
end Erdos287.Scheme14
