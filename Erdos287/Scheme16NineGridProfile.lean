import Erdos287.Scheme15GridProfiles
import Erdos287.Scheme14NineGrid

/-! A small integral profile with 36 distinct secants. -/
namespace Erdos287.Scheme16NineGrid
open Finset Scheme14FiveCRT Scheme15Grid
open Scheme12ExplicitFar (tower)
open Scheme14NineGrid (position)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def m : ℕ := 2^3581
def B : ℕ := 3500640
def ordinate : Fin 9 → ℕ := ![0,990,1440,1683,1760,1980,2040,7920,B]

theorem profile :
    (∀ i, position i ≤ 8 ∧ ordinate i ≤ B) ∧
    (∀ i h : Fin 9, i < h → position i < position h ∧ ordinate i < ordinate h) := by
  decide +kernel

theorem divisible :
    ∀ i h : Fin 9, i < h → ordinate h - ordinate i ∣ ordinate 8 - ordinate i := by
  decide +kernel

theorem distinct_secants :
    ∀ i h : Fin 9, i < h → ∀ j l : Fin 9, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l := by
  decide +kernel

def J : ℕ := 2*9*m^2+1
def R : ℕ := (B+5001)*(J+1)
def Y : ℕ := 8*(2*R)+J
def exponent : ℕ := 9*m*(1+36*m^2*(2*(B*Y+1)+Nat.clog 2 (Y+1)))

theorem ceil_log_y : Nat.clog 2 (Y+1) = 7192 := by
  apply le_antisymm (Nat.clog_le_of_le_pow (by decide +kernel))
  have h : ¬ Nat.clog 2 (Y+1) ≤ 7191 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    decide +kernel
  exact Nat.lt_of_not_ge h

theorem height_bound : 2^17965 ≤ exponent ∧ exponent < 2^17966 := by
  rw [exponent,ceil_log_y]
  decide +kernel

private theorem room_step {a v z w : ℕ} (ap : 1 ≤ a) (h : v = z+(w+1)) :
    1 ≤ a ∧ a ≤ a*v+1 := by
  subst v
  exact ⟨ap,Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem nine_array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower 14382 ∧
      ∃ A : ArrayData position m (2*Δ) L,
      (∏ z : Fin 9 × Fin m, A.site z.1 z.2) ≤ tower 17966 := by
  have step : 1 ≤ B ∧ B ≤ B*Y+1 := room_step
    (z:=8*(2*R)) (w:=2*9*m^2) (by decide) (by unfold Y J; rfl)
  exact height_array (n:=m) (B:=B) (k:=8) (e:=36) (j:=J) (r:=R)
    (y:=Y) (a:=3581) (v:=3) position ordinate 8 (by decide +kernel)
    (fun _ _ h => (profile.2 _ _ h).1) (fun _ _ h => (profile.2 _ _ h).2)
    (fun g => (profile.1 g).1) (fun g => (profile.1 g).2)
    divisible distinct_secants (pow_pos (by decide : (0 : ℕ) < 2) _) (by decide) (by decide +kernel)
    rfl rfl rfl step height_bound.2 rfl (by decide) (by decide)
    (room (by decide) (by decide))

end
end Erdos287.Scheme16NineGrid
