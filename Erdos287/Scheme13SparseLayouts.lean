import Erdos287.Scheme13SparseCRT
import Erdos287.Scheme12FarCDF

/-! Actual layouts obtained by restricting a single CRT translate. -/
namespace Erdos287.Scheme13SparseLayouts
open Finset Scheme12SparseGrid Scheme12ExplicitFar Scheme12FarAssembly Scheme13SparseCRT
noncomputable section

theorem row_identity : ∀ a i, position (row a i) = pos (spacing a) i := by decide +kernel

theorem index_of_selected {d : ℕ} (hd : selected d) : ∃ a, spacing a = d := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure Good {d n : ℕ} (F : Layout d n) : Prop where
  small : F.D ≤ F.U
  unit : F.Δ ≤ F.U
  lower : 4 ≤ F.U
  limit : F.U ≤ tower 5262
  different : Function.Injective (slopes F)

private theorem close4 {u q B : ℕ} (h : 9999*(2*u) ≤ 10000*q) (hq : q ≤ B) :
    u ≤ B := by omega

variable {n Δ H : ℕ}

theorem restrict_layout (x : ArrayData n Δ H) (np : 0 < n) (dp : 4 ≤ Δ)
    (lim : (∏ z : Fin 12 × Fin n, x.site z.1 z.2) ≤ tower 5262) (a : Fin 5) :
    ∃ F : Layout (spacing a) n, Good F := by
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
    D := U
    step_pos := hp
    scale_pos := up
    site_bound := fun g i => ⟨(x.bounds _ _).1,bound _ _⟩
    site_dvd := fun g i => dvd_mul_of_dvd_left (dv _ _) _
    spacing := by
      intro g h gh i j
      have r := x.spec _ _ (mono (show g < h from gh)) i j
      rw [row_identity,row_identity] at r
      exact r }
  refine ⟨F,⟨le_rfl,sub,dp.trans sub,lim,?_⟩⟩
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

private theorem choose_constants (B j : ℕ) :
    j < (2*B+10001)*(j+1) ∧ 2*B*j < (2*B+10001)*(j+1) ∧
    10000*(j+1) ≤ (2*B+10001)*(j+1) := by
  refine ⟨?_,?_,Nat.mul_le_mul_right _ (by omega)⟩ <;> nlinarith

private theorem tower_bound {h u : ℕ} (a : u < 2^(2^h:ℕ)) : u ≤ tower h := a.le

private theorem assemble {n B j r y t e : ℕ}
    (np : 0 < n) (bb : ∀ g, ordinate g ≤ B) (hj : j = 24*n^2+1)
    (hr : r = (2*B+10001)*(j+1)) (hy : y = 164*r+j)
    (bt : B ≤ t) (ht : t = Nat.lcmUpto (B*y+1)) (he : e = 66*n^2)
    (size : ∀ v : Fin 12 × Fin n → ℕ, (∀ i, v i ≤ 2*(B+t*y)^e) →
      (∏ i, v i) < 2^(2^5262:ℕ)) :
    ∃ x : ArrayData n (t*r) (2*(B+t*y)^e),
      (∏ z : Fin 12 × Fin n, x.site z.1 z.2) ≤ tower 5262 ∧
      ∀ d, selected d → ∃ F : Layout d n, Good F := by
  obtain ⟨p,q,s⟩ := choose_constants B j
  rw [← hr] at p q s
  have tp : 0 < t := ht.symm ▸ Nat.lcmUpto_pos _
  have h4 : 4 ≤ t*r :=
    (show 4 ≤ 10000*(j+1) by omega).trans (s.trans (Nat.le_mul_of_pos_left _ tp))
  subst e
  obtain ⟨x⟩ := translate_all np bb hj p q s hy bt ht
  have lim : (∏ z : Fin 12 × Fin n, x.site z.1 z.2) ≤ tower 5262 := by
    exact tower_bound (h:=5262) (size (fun z => x.site z.1 z.2) (fun v => (x.bounds v.1 v.2).2))
  refine ⟨x,lim,?_⟩
  intro d sel
  obtain ⟨a,rfl⟩ := index_of_selected sel
  exact restrict_layout x np h4 lim a

theorem sparse_layouts :
    ∃ x : ArrayData m (T*P) (2*(b+T*Y)^E),
      (∏ z : Fin 12 × Fin m, x.site z.1 z.2) ≤ tower 5262 ∧
      ∀ d : ℕ, selected d → ∃ F : Layout d m, Good F :=
  @assemble m b J P Y T E (pow_pos (show 0 < (2:ℕ) by decide) 870)
    (fun g => (profile_bounds.2.2.2.2.2.1 g).2) rfl rfl rfl lcm_lower rfl rfl site_product_bound

theorem layouts_of_selected (d : ℕ) (sel : selected d) :
    ∃ F : Layout d m, Good F := by
  obtain ⟨_,_,res⟩ := sparse_layouts
  exact res d sel

end
end Erdos287.Scheme13SparseLayouts
