import Erdos287.Scheme16MITMLists
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

variable {xs ys : List ℕ} {n k z : ℕ}

theorem ordered_lower (ok : ordered k xs = true) (mem : z ∈ xs) : k ≤ z := by
  induction xs generalizing k with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl|h
    · exact ok.1
    exact ok.1.trans (ih ok.2 h)

/-- Linear simultaneous scan. A discarded head cannot appear after
the larger head of the other list. -/
theorem apart_sound (h : apart n xs ys = true) (ax : ordered 0 xs = true)
    (ay : ordered 0 ys = true) (hx : z ∈ xs) (hy : z ∈ ys) : False := by
  induction n generalizing xs ys with
  | zero => simp [apart] at h
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have ox : ordered x xs = true := by simpa [ordered] using ax
        have oy : ordered y ys = true := by simpa [ordered] using ay
        rw [apart] at h
        split at h
        · rename_i lt
          rcases List.mem_cons.mp hx with rfl|hx
          · rcases List.mem_cons.mp hy with rfl|hy
            · omega
            exact lt.not_ge (ordered_lower oy hy)
          have down : ordered 0 xs = true := by
            cases xs with
            | nil => rfl
            | cons u us => simp [ordered] at ox ⊢;exact ox.2
          exact ih h down ay hx hy
        split at h
        · rename_i lt
          rcases List.mem_cons.mp hy with rfl|hy
          · rcases List.mem_cons.mp hx with rfl|hx
            · omega
            exact lt.not_ge (ordered_lower ox hx)
          have down : ordered 0 ys = true := by
            cases ys with
            | nil => rfl
            | cons u us => simp [ordered] at oy ⊢;exact oy.2
          exact ih h ax down hx hy
        contradiction

theorem disjoint_of_passes (h : passes xs ys = true) (hx : z ∈ xs) (hy : z ∈ ys) : False := by
  simp only [passes,Bool.and_eq_true] at h
  exact apart_sound h.2 h.1.1 h.1.2 hx hy

end Erdos287.Scheme16MITM
