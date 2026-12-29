import Erdos287.Scheme15GridHeight
import Erdos287.Scheme14ThreeGridProfile
import Erdos287.Scheme14FiveProfile
import Erdos287.Scheme14NineGridProfile

/-! Simultaneous site and product estimates for the three consecutive profiles.
Only small inequalities involving the numbers of rows enter the extra estimates. -/
namespace Erdos287.Scheme15Grid
open Finset Scheme14FiveCRT
open Scheme12ExplicitFar (tower)
noncomputable section

theorem room {G u : ℕ} (g : G ≤ 12) (h : 12 ≤ u) : G * 256 ≤ 2^u :=
  (Nat.mul_le_mul_right _ g).trans ((by decide : 12 * 256 ≤ (2:ℕ)^12).trans
    (Nat.pow_le_pow_right (by decide) h))

private theorem small {B z w y : ℕ} (bp : 1 ≤ B) (hy : y = z + (w + 1)) :
    1 ≤ B ∧ B ≤ B * y + 1 := by
  subst y
  have h : 1 ≤ z + (w + 1) := by omega
  exact ⟨bp, (Nat.le_mul_of_pos_right _ h).trans (Nat.le_succ _)⟩

open Scheme14ThreeGrid in
theorem three_array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower 502 ∧
      ∃ x : ArrayData position (2^120) (2*Δ) L,
      (∏ z : Fin 3 × Fin (2^120), x.site z.1 z.2) ≤ tower 623 := by
  have step : ∀ n, 1 ≤ 3 ∧ 3 ≤ 3*Y n+1 := by
    intro n
    unfold Y R J
    omega
  have ht := dyadic_bound (r:=120) (by decide)
  rw [show 5 * 120 + 23 = (623:ℕ) by decide] at ht
  exact height_array (B:=3) (k:=2) (e:=3) (j:=J (2^120)) (r:=R (2^120))
    (y:=Y (2^120)) (a:=120) (v:=1)
    position ordinate 2 (by decide +kernel) (fun _ _ h => h)
    (fun i h ih => profile.2.2.1 i h ih) profile.1 profile.2.1 profile.2.2.2 secants
    (pow_pos (by decide : (0 : ℕ) < 2) _) (by decide) (by decide +kernel) rfl rfl rfl
    (step _) ht rfl (by decide)
    (by decide) (room (by decide) (by decide))

open Scheme12SparseGrid (m) in
open Scheme14FiveProfile in
theorem five_array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower 3510 ∧
      ∃ A : ArrayData x m (2*Δ) L,
      (∏ z : Fin 5 × Fin m, A.site z.1 z.2) ≤ tower 4382 := by
  have step : 1 ≤ 81 ∧ 81 ≤ 81*Y+1 := small (z:=4*(2*R)) (w:=2*5*m^2) (by decide) (by unfold Y J; rfl)
  exact height_array (n:=m) (B:=81) (k:=4) (e:=10) (j:=J) (r:=R)
    (y:=Y) (a:=870) (v:=2) x b 4 (by decide +kernel)
    (fun _ _ h => h) (fun i h ih => profile.2.2.1 i h ih) profile.1 profile.2.1
    profile.2.2.2 secants (pow_pos (by decide : (0 : ℕ) < 2) _) (by decide) (by decide +kernel)
    rfl rfl rfl step height rfl (by decide) (by decide)
    (room (by decide) (by decide))

open Scheme14NineGrid in
theorem nine_array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower 18346 ∧
      ∃ A : ArrayData position m (2*Δ) L,
      (∏ z : Fin 9 × Fin m, A.site z.1 z.2) ≤ tower 22849 := by
  have step : 1 ≤ B ∧ B ≤ B*Y+1 := small (z:=8*(2*R)) (w:=2*9*m^2) (by decide) (by unfold Y J; rfl)
  exact height_array (n:=m) (B:=B) (k:=8) (e:=36) (j:=J) (r:=R)
    (y:=Y) (a:=4500) (v:=3) position ordinate 8 (by decide +kernel)
    (fun _ _ h => (profile.2 _ _ h).1) (fun _ _ h => (profile.2 _ _ h).2)
    (fun g => (profile.1 g).1) (fun g => (profile.1 g).2)
    divisible distinct_secants (pow_pos (by decide : (0 : ℕ) < 2) _) (by decide) (by decide +kernel)
    rfl rfl rfl step height_bound.2 rfl (by decide) (by decide)
    (room (by decide) (by decide))

end
end Erdos287.Scheme15Grid