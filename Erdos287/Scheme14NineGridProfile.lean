import Erdos287.Scheme14NineGridLayout
import Erdos287.Scheme14FiveCRT

/-!
Nine increasing ordinates over equally spaced positions. The last
ordinate is a simultaneous CRT representative for the first eight.
Strict separation holds even for the unscaled ordinate differences.
Only the exponent in the product-height bound is evaluated.
-/
namespace Erdos287.Scheme14NineGrid
open Scheme14FiveCRT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def position (g : Fin 9) := g.val
def B : ℕ := 76718303924382890937016492465251844979266378991745
def ordinate : Fin 9 → ℕ := ![0,1,3,9,45,1665,29985,623745,B]

theorem profile :
    (∀ i, position i ≤ 8 ∧ ordinate i ≤ B) ∧
    (∀ i h : Fin 9, i < h → position i < position h ∧ ordinate i < ordinate h) := by
  decide +kernel

theorem divisible :
    ∀ i h : Fin 9, i < h → ordinate h - ordinate i ∣ ordinate 8 - ordinate i := by
  decide +kernel

theorem distinct_differences :
    ∀ i h : Fin 9, i < h → ∀ j l : Fin 9, j < l →
      ordinate h - ordinate i = ordinate l - ordinate j → i = j ∧ h = l := by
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

theorem ceil_log_y : Nat.clog 2 (Y+1) = 9174 := by
  apply le_antisymm (Nat.clog_le_of_le_pow (by decide +kernel))
  have h : ¬ Nat.clog 2 (Y+1) ≤ 9173 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    decide +kernel
  exact Nat.lt_of_not_ge h

theorem height_bound : 2^22848 ≤ exponent ∧ exponent < 2^22849 := by
  rw [exponent,ceil_log_y]
  decide +kernel

theorem array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ ∃ x : ArrayData position m (2*Δ) L,
      (∏ z : Fin 9 × Fin m, x.site z.1 z.2) ≤ Scheme12ExplicitFar.tower 22849 :=
  make_array (B:=B) (k:=8) (e:=36) (j:=J) (r:=R) (y:=Y)
    position ordinate 8 (by decide +kernel)
    (fun _ _ h => (profile.2 _ _ h).1) (fun _ _ h => (profile.2 _ _ h).2)
    (fun g => (profile.1 g).1) (fun g => (profile.1 g).2)
    divisible distinct_secants (by decide +kernel) (by decide) (by decide +kernel)
    rfl rfl rfl (by decide +kernel) height_bound.2

end Erdos287.Scheme14NineGrid
