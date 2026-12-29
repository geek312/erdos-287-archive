import Erdos287.Scheme12ExplicitFar

/-!
A consecutive nine-row layout. The step is measured between consecutive
rows and all offsets are controlled to one part in ten thousand.
-/
namespace Erdos287.Scheme14NineGrid
open Scheme12ExplicitFar (tower)

def m : ℕ := 2^4500

structure Layout (n : ℕ) where
  site : Fin 9 → Fin n → ℕ
  Δ : ℕ
  U : ℕ
  D : ℕ
  step_pos : 0 < Δ
  scale_pos : 0 < U
  site_bound : ∀ g i, 0 < site g i ∧ site g i ≤ D
  site_dvd : ∀ g i, site g i ∣ U * Δ
  spacing : ∀ g h : Fin 9, g.val < h.val → ∀ i j : Fin n,
    let q := site h j - site g i
    q ∣ site g i ∧ 9999 * ((h.val - g.val) * Δ) ≤ 10000 * q ∧
      10000 * q ≤ 10001 * ((h.val - g.val) * Δ)

variable {n : ℕ}

def Layout.slope (F : Layout n) (g : Fin 9) (i : Fin n) := F.U * F.Δ / F.site g i

def slopes (F : Layout n) (z : Fin 9 × Fin n) := F.slope z.1 z.2

structure Good (F : Layout n) : Prop where
  small : F.D ≤ F.U
  unit : F.Δ ≤ F.U
  lower : 4 ≤ F.U
  limit : F.U ≤ tower 24000
  different : Function.Injective (slopes F)

variable {F : Layout n}

theorem Good.slope_pos (_h : Good F) (z : Fin 9 × Fin n) : 0 < slopes F z :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.scale_pos F.step_pos) (F.site_dvd z.1 z.2))
    (F.site_bound z.1 z.2).1

theorem tower_of_square {u h k : ℕ} (hl : u ≤ tower h) (hh : h+1 ≤ k) :
    u*u ≤ tower k := by
  refine (Nat.mul_le_mul hl hl).trans ?_
  unfold tower
  rw [← pow_add,← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hh)

theorem Good.cap (h : Good F) (z : Fin 9 × Fin n) : slopes F z ≤ tower 36000 :=
  (Nat.div_le_self (F.U * F.Δ) (F.site z.1 z.2)).trans
    ((Nat.mul_le_mul_left _ h.unit).trans (tower_of_square h.limit (by decide)))

end Erdos287.Scheme14NineGrid
