import Erdos287.Scheme15GridLayouts
import Erdos287.Scheme15Consecutive
import Erdos287.Scheme14ThreeGrid

/-! Simultaneous disjoint pair counts at the compressed thresholds. -/
namespace Erdos287.Scheme15Grid
open Scheme15 Scheme5
open Scheme12ExplicitFar (tower)
noncomputable section
set_option maxHeartbeats 1400000

open Scheme14ThreeGrid in
theorem three {M : ℕ}
    (s : ∀ A : Fin 3 × Fin (2^120) → ℕ, (∀ z, 0 < A z) → Function.Injective A →
      (∀ z, A z ≤ tower 10000) → ∀ N ≥ tower 40000, Scheme15Trial.Good 1 A N)
    (big : 2^tower 502 ≤ M) : Many (3*2^120) (4998/10000) M := by
  obtain ⟨δ,L,dp,sb,x,lim⟩ := three_array
  have hp := (by decide : 0 < 4).trans_le dp
  have ne := pow_pos (by decide : (0:ℕ)<2) 120
  have up := dp.trans (unit x ne)
  have sm := lim.trans (Scheme14NineGrid.tower_mono (by decide : 623 ≤ 240000))
  have trial := s (slopes x) (positive x hp) (injective x hp)
    (cap x ne lim (by decide))
  refine consecutive (h:=502) (U:=U x) (t:=40000) (d:=1) (D:=L) x.site up hp sm (by decide)
    (by decide) (by decide) sb big ?_ ?_ trial
  · intro g i
    exact ⟨(x.bounds g i).1,(x.bounds g i).2,bound x g i,
      dvd_mul_of_dvd_left (dvd x g i) _⟩
  intro g h gh _ i j
  let a := 2*(h.val-g.val)
  have l : 2 ≤ a := by unfold a; omega
  have u : a ≤ 4 := by unfold a; omega
  refine ⟨a,l,by omega,?_,?_⟩
  · have : (a:ℝ) ≤ 4 := by exact_mod_cast u
    linarith only [this]
  have spec := x.spec g h gh i j
  dsimp only [position] at spec
  rw [show (h.val-g.val)*(2*δ) = a*δ by unfold a; ring] at spec
  exact spec

open Scheme12ExplicitFar Scheme13SparseLayouts Scheme12FarAssembly in
open Scheme12SparseGrid (m) in
theorem five {M : ℕ}
    (s : ∀ F : Layout 1 m, Good F → ∀ N ≥ tower 40000, Scheme15Trial.Good 1 (slopes F) N)
    (big : 2^tower 3510 ≤ M) : Many (5*m) (2499/10000) M := by
  obtain ⟨F,gf,lim,sb⟩ := five_layout
  have sm := lim.trans (Scheme14NineGrid.tower_mono (by decide : 4382 ≤ 240000))
  refine consecutive (h:=3510) (t:=40000) (d:=1) F.site gf.lower F.step_pos sm (by decide)
    (by decide) (by decide) sb big ?_ ?_ (s F gf)
  · intro g i
    exact ⟨(F.site_bound g i).1,(F.site_bound g i).2,
      (F.site_bound g i).2.trans gf.small,F.site_dvd g i⟩
  intro g h gh _ i j
  let a := pos 1 h-pos 1 g
  have l : 2 ≤ a := by unfold a pos; split_ifs <;> omega
  have u : a ≤ 8 := by unfold a pos; split_ifs <;> omega
  refine ⟨a,l,u,?_,F.spacing g h gh i j⟩
  have : (a:ℝ) ≤ 8 := by exact_mod_cast u
  linarith only [this]

open Scheme14NineGrid in
theorem nine {M : ℕ}
    (s : ∀ F : Layout m, Good F → ∀ N ≥ tower 240000, Scheme15Trial.Good 2 (slopes F) N)
    (big : 2^tower 18346 ≤ M) : Many (9*m) (2856/10000) M := by
  obtain ⟨F,gf,lim,sb⟩ := nine_layout
  have sm := lim.trans (tower_mono (by decide : 22849 ≤ 240000))
  refine consecutive (h:=18346) (t:=240000) (d:=2) F.site gf.lower F.step_pos sm (by decide)
    (by decide) (by decide) sb big ?_ ?_ (s F gf)
  · intro g i
    exact ⟨(F.site_bound g i).1,(F.site_bound g i).2,
      (F.site_bound g i).2.trans gf.small,F.site_dvd g i⟩
  intro g h gh valid i j
  unfold ValidDiff at valid
  rw [Nat.dist_eq_sub_of_le gh.le] at valid
  have u : h.val - g.val ≤ 7 := valid.2
  refine ⟨h.val-g.val,valid.1,by omega,?_,F.spacing g h gh i j⟩
  have : ((h.val-g.val:ℕ):ℝ) ≤ 7 := by exact_mod_cast u
  linarith only [this]

end
end Erdos287.Scheme15Grid
