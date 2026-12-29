import Erdos287.Scheme14ThreeGrid

/-! Exclusion under a finite three-row prime supply. This separates
the numerical threshold from its analytic input. -/
namespace Erdos287.Scheme14
open Finset Real Scheme14ThreeGrid
open Scheme12ExplicitFar (tower)
noncomputable section

theorem three_lock_of_supply {r k t M : ℕ} (hr : 0 < r)
    (hk : (5*r+23)+1 ≤ k) (lo : 6 ≤ t) (hi : t ≤ 240000)
    (s : Scheme14ThreeGrid.Supply (2^r) (tower k) (tower t))
    (big : 2^(tower ((5*r+23)+1)) ≤ M) : Locked (4998/10000) M := by
  obtain ⟨δ,L,dp,x,lim⟩ := Scheme14ThreeGrid.array hr
  have hp : 0 < δ := (by decide : 0 < 4).trans_le dp
  have large : 1000000 ≤ tower t :=
    (by decide : 1000000 ≤ (10:ℕ)^10).trans (Scheme13ClosedGRHFar.onset_general lo)
  have hm := nine_height (h:=5*r+23) (by omega) hi (up x) lim
  exact Scheme14ThreeGrid.lock x hp large (hm.trans big) (s (slopes x)
    (positive x hp) (injective x hp) (cap x (by positivity) lim hk))

theorem three_exclusion {M : ℕ} (l : Locked (4998/10000) M) : ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  have incompatible := (l.low h rfl).trans_lt (Scheme13Near.harmonic_upper h)
  have c : 1 ≤ (4998/10000:ℝ)*exp 1 := by linarith [exp_one_gt_d9]
  have low := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) (A.max' h.nonempty))
  exact (not_le_of_gt ((lt_div_iff₀ (exp_pos 1)).mp incompatible)) (by linarith only [low])

theorem three_group_effective_bound_of_supply {r k t M : ℕ} (hr : 0 < r)
    (hk : (5*r+23)+1 ≤ k) (lo : 6 ≤ t) (hi : t ≤ 240000)
    (s : Scheme14ThreeGrid.Supply (2^r) (tower k) (tower t))
    (ex : ExceptionalMax M) : M < 2^(tower ((5*r+23)+1)) :=
  lt_of_not_ge fun big => three_exclusion (three_lock_of_supply hr hk lo hi s big) ex

end
end Erdos287.Scheme14
