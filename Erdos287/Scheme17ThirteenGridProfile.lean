import Erdos287.Scheme15GridProfiles

/-! A small integral profile with 78 distinct secants. -/
namespace Erdos287.Scheme17ThirteenGrid
open Finset Scheme14FiveCRT Scheme15Grid
open Scheme12ExplicitFar (tower)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def position (g : Fin 13) := g.val
def m : ℕ := 2^11308
def B : ℕ := 456515958946582521538352433193508052430279680
def ordinate : Fin 13 → ℕ := ![0,31680,44055,46080,47430,53856,56320,63360,65280,70380,94680,253440,B]

theorem profile :
    (∀ i, position i ≤ 12 ∧ ordinate i ≤ B) ∧
    (∀ i h : Fin 13, i < h → position i < position h ∧ ordinate i < ordinate h) := by
  decide +kernel

theorem divisible :
    ∀ i h : Fin 13, i < h → ordinate h - ordinate i ∣ ordinate 12 - ordinate i := by
  decide +kernel

theorem thirteen_distinct_secants :
    ∀ i h : Fin 13, i < h → ∀ j l : Fin 13, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l := by
  decide +kernel

def J : ℕ := 2*13*m^2+1
def R : ℕ := (B+5001)*(J+1)
def Y : ℕ := 12*(2*R)+J
def exponent : ℕ := 13*m*(1+78*m^2*(2*(B*Y+1)+Nat.clog 2 (Y+1)))

theorem ceil_log_y : Nat.clog 2 (Y+1) = 22774 := by
  apply le_antisymm (Nat.clog_le_of_le_pow (by decide +kernel))
  have h : ¬ Nat.clog 2 (Y+1) ≤ 22773 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    decide +kernel
  exact Nat.lt_of_not_ge h

theorem height_bound : 2^56856 ≤ exponent ∧ exponent < 2^56857 := by
  rw [exponent,ceil_log_y]
  decide +kernel

private theorem room_step {a v z w : ℕ} (ap : 1 ≤ a) (h : v = z+(w+1)) :
    1 ≤ a ∧ a ≤ a*v+1 := by
  subst v
  exact ⟨ap,Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (by omega))⟩

private theorem lift_room {h : ℕ} (a : 12 ≤ h) : 13*256 ≤ 2^h :=
  (by decide : 13*256 ≤ (2:ℕ)^12).trans (Nat.pow_le_pow_right (by decide) a)

theorem thirteen_array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower 45546 ∧
      ∃ A : ArrayData position m (2*Δ) L,
      (∏ z : Fin 13 × Fin m, A.site z.1 z.2) ≤ tower 56857 := by
  have step : 1 ≤ B ∧ B ≤ B*Y+1 := room_step
    (z:=12*(2*R)) (w:=2*13*m^2) (by decide) (by unfold Y J; rfl)
  exact height_array (n:=m) (B:=B) (k:=12) (e:=78) (j:=J) (r:=R)
    (y:=Y) (a:=11308) (v:=3) position ordinate 12 (by decide +kernel)
    (fun _ _ h => (profile.2 _ _ h).1) (fun _ _ h => (profile.2 _ _ h).2)
    (fun g => (profile.1 g).1) (fun g => (profile.1 g).2)
    divisible thirteen_distinct_secants (pow_pos (by decide : (0 : ℕ) < 2) _) (by decide) (by decide +kernel)
    rfl rfl rfl step height_bound.2 rfl (by decide) (by decide)
    (lift_room (by decide))

end
end Erdos287.Scheme17ThirteenGrid
