import Erdos287.Scheme14EffectiveLock
import Erdos287.Scheme14NineGrid

/-!
A prime pair in two occupied rows of cyclic distance at least two
forces a common omission at height at least 0.2856 M. All large
exponents occur only through symbolic monotonicity arguments.
-/
namespace Erdos287.Scheme14
open Finset Scheme5 Scheme9Isolation
open Scheme12ExplicitFar (tower height_step threshold_le)
open Scheme14NineGrid (m Layout Good slopes grid_tight)
noncomputable section
set_option maxHeartbeats 1400000

theorem nine_height {h t u : ℕ} (hh : 18 ≤ h) (ht : t ≤ 240000)
    (hp : 0 < u) (hu : u ≤ tower h) :
    u * (tower t + BThreshold u + 1) ≤ 2^(tower (h+1)) := by
  have hl : 240000 ≤ (2:ℕ)^h :=
    (show 240000 ≤ (2:ℕ)^18 by decide).trans (Nat.pow_le_pow_right (by decide) hh)
  have hl' : 8 ≤ tower h := (show 8 ≤ (2:ℕ)^3 by decide).trans
    (Nat.pow_le_pow_right (by decide) (le_trans (by decide) hl))
  have he : 2^t ≤ tower h := Nat.pow_le_pow_right (by decide) (ht.trans hl)
  have eq : tower (h+1) = tower h*tower h := by
    unfold tower
    rw [pow_succ,mul_two,pow_add]
  rw [eq]
  apply height_step hl' he
  have pu := (Nat.lt_two_pow_self (n:=u)).le
  have bu : u * BThreshold u ≤ 2^(7*tower h) := by
    refine (Nat.mul_le_mul pu (threshold_le hp)).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pu)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show tower t + BThreshold u + 1 = tower t + 1 + BThreshold u by omega,
    Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) bu

theorem nine_common {M N₀ n : ℕ} (F : Layout n) (gf : Good F)
    (big : 1000000 ≤ N₀) (hd : F.U * (N₀ + BThreshold F.U + 1) ≤ M)
    (supply : ∀ N ≥ N₀, ∃ t ∈ sampleWindow N, ∃ g h : Fin 9,
      g.val < h.val ∧ ValidDiff 9 2 g h ∧
      (∃ i, Nat.Prime (slopes F (g,i)*t+1)) ∧ ∃ j, Nat.Prime (slopes F (h,j)*t+1)) :
    Locked (2856/10000) M := by
  have hm : 1000000*F.U ≤ M := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega)).trans hd
  obtain ⟨t,mt,g,h,gh,valid,⟨i,pg⟩,j,ph⟩ := supply _ (trial_bounds F.scale_pos hm hd).1
  unfold ValidDiff at valid
  rw [Nat.dist_eq_sub_of_le gh.le] at valid
  have hi : h.val - g.val ≤ 7 := valid.2
  have hit := common_hit F.scale_pos F.step_pos hm hd mt valid.1 (by omega)
    (F.site_bound g i).1 (F.site_bound h j).1 ((F.site_bound g i).2.trans gf.small)
    (F.site_dvd g i) (F.site_dvd h j) (F.spacing g h gh i j) pg ph
  apply locked_hit (by norm_num) _ (by omega) hit
  have : ((h.val-g.val:ℕ):ℝ) ≤ 7 := by exact_mod_cast hi
  linarith only [this]

theorem nine_lock {M : ℕ}
    (supply : ∀ F : Layout m, Good F → ∀ N ≥ tower 240000,
      ∃ n ∈ sampleWindow N, ∃ g h : Fin 9, g.val < h.val ∧ ValidDiff 9 2 g h ∧
      (∃ i, Nat.Prime (slopes F (g,i)*n+1)) ∧ ∃ j, Nat.Prime (slopes F (h,j)*n+1))
    (hM : 2^(tower 22850) ≤ M) : Locked (2856/10000) M := by
  obtain ⟨F,gf,lim⟩ := grid_tight
  have big : 1000000 ≤ tower 240000 :=
    (show 1000000 ≤ (10:ℕ)^10 by decide).trans
      (Scheme13ClosedGRHFar.onset_general (by decide))
  have h := nine_height (by decide : 18 ≤ 22849) le_rfl F.scale_pos lim
  have eq := congrArg (fun k => (2:ℕ)^tower k) (show (22849:ℕ)+1 = 22850 by decide)
  exact nine_common F gf big ((h.trans_eq eq).trans hM) (supply F gf)

end
end Erdos287.Scheme14
