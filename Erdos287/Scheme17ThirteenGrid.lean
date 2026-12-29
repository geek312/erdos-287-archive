import Erdos287.Scheme17ThirteenGridProfile

namespace Erdos287.Scheme17ThirteenGrid
open Finset Scheme14FiveCRT
open Scheme12ExplicitFar (tower)
open Scheme14NineGrid (tower_of_square)
noncomputable section

structure Layout (n : ℕ) where
  site : Fin 13 → Fin n → ℕ
  Δ : ℕ
  U : ℕ
  D : ℕ
  step_pos : 0 < Δ
  scale_pos : 0 < U
  site_bound : ∀ g i, 0 < site g i ∧ site g i ≤ D
  site_dvd : ∀ g i, site g i ∣ U * Δ
  spacing : ∀ g h : Fin 13, g.val < h.val → ∀ i j : Fin n,
    let q := site h j - site g i
    q ∣ site g i ∧ 9999 * ((h.val - g.val) * Δ) ≤ 10000 * q ∧
      10000 * q ≤ 10001 * ((h.val - g.val) * Δ)

variable {n : ℕ}

def Layout.slope (F : Layout n) (g : Fin 13) (i : Fin n) := F.U * F.Δ / F.site g i

def slopes (F : Layout n) (z : Fin 13 × Fin n) := F.slope z.1 z.2

structure Good (F : Layout n) : Prop where
  small : F.D ≤ F.U
  unit : F.Δ ≤ F.U
  lower : 4 ≤ F.U
  limit : F.U ≤ tower 56857
  different : Function.Injective (slopes F)

variable {F : Layout n}

theorem Good.slope_pos (_h : Good F) (z : Fin 13 × Fin n) : 0 < slopes F z :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.scale_pos F.step_pos) (F.site_dvd z.1 z.2))
    (F.site_bound z.1 z.2).1

theorem Good.cap (h : Good F) (z : Fin 13 × Fin n) : slopes F z ≤ tower 58000 :=
  (Nat.div_le_self (F.U * F.Δ) (F.site z.1 z.2)).trans
    ((Nat.mul_le_mul_left _ h.unit).trans (tower_of_square h.limit (by decide)))

private theorem thirteen_pack {n δ L : ℕ} (np : 0 < n) (dp : 4 ≤ δ)
    (x : ArrayData position n (2*δ) L)
    (sb : 2^256 * L ≤ tower 45546)
    (lim : (∏ z : Fin 13 × Fin n, x.site z.1 z.2) ≤ tower 56857) :
    ∃ F : Layout n, Good F ∧ F.U ≤ tower 56857 ∧ 2^256 * F.D ≤ tower 45546 := by
  let V (z : Fin 13 × Fin n) := x.site z.1 z.2
  let U := ∏ z, V z
  have hp : 0 < 2*δ := by omega
  have up : 0 < U := prod_pos fun _ _ => (x.bounds _ _).1
  have dv (g : Fin 13) (i : Fin n) : x.site g i ∣ U :=
    dvd_prod_of_mem V (mem_univ (g,i))
  have bound (g : Fin 13) (i : Fin n) : x.site g i ≤ U := Nat.le_of_dvd up (dv g i)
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
  refine ⟨F,⟨min_le_left _ _,sub,(by omega : 4 ≤ U),lim,?_⟩,lim,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans sb⟩
  have id (g : Fin 13) (i : Fin n) : F.site g i * F.slope g i = F.U*F.Δ :=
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


theorem thirteen_layout :
    ∃ F : Layout m, Good F ∧ F.U ≤ tower 56857 ∧ 2^256 * F.D ≤ tower 45546 := by
  obtain ⟨_,_,dp,sb,A,lim⟩ := thirteen_array
  exact thirteen_pack (pow_pos (by decide) _) dp A sb lim

end
end Erdos287.Scheme17ThirteenGrid
