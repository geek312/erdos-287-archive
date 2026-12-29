import Erdos287.Scheme14FiveProfile

/-! Independent five-row profiles. Work at half the layout abscissae so
the translated array can use twice the eventual common step. -/
namespace Erdos287.Scheme16FiveGrid
open Scheme12ExplicitFar

def position (d : ℕ) (i : Fin 5) : ℕ :=
  if i.val ≤ 2 then i.val else d+i.val-1

def ordinate (d : ℕ) : Fin 5 → ℕ :=
  if d ≤ 2 then ![0,5,6,10,30] else
  if d = 3 then ![0,2,3,4,24] else ![0,2,3,4,12]

def B (d : ℕ) := ordinate d 4

theorem dist (d : ℕ) (g h : Fin 5) (Δ : ℕ) :
    (pos d h - pos d g)*Δ = (position d h - position d g)*(2*Δ) := by
  have id (i : Fin 5) : pos d i = 2*position d i := rfl
  rw [id,id,← Nat.mul_sub]
  ring

def Valid (d : ℕ) : Prop :=
  (∀ i h : Fin 5, i < h → position d i < position d h) ∧
  (∀ i h : Fin 5, i < h → ordinate d i < ordinate d h) ∧
  (∀ i, position d i ≤ d+3) ∧
  (∀ i, ordinate d i ≤ B d) ∧
  (∀ i h : Fin 5, i < h → ordinate d h - ordinate d i ∣ B d - ordinate d i) ∧
  (∀ i h : Fin 5, i < h → ∀ j l : Fin 5, j < l →
    (ordinate d h - ordinate d i) * (position d l - position d j) =
    (ordinate d l - ordinate d j) * (position d h - position d i) → i = j ∧ h = l)

theorem valid {d : ℕ} (hd : d=1 ∨ selected d) : Valid d := by
  rcases hd with rfl | (rfl | rfl | rfl | rfl | rfl) <;>
    unfold Valid <;> decide +kernel

end Erdos287.Scheme16FiveGrid

