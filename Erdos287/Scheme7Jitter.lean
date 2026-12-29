import Erdos287.GroupedConstruction

namespace Erdos287.Scheme7

/-- Different groups use different, almost equal arithmetic steps. -/
def jitter {G m : ℕ} (g : Fin G) (i : Fin m) : ℕ :=
  (m * G + g.val + 1) * i.val

theorem jitter_lt {G m : ℕ} (g : Fin G) (i : Fin m) :
    jitter g i < 2 * G * m^2 := by
  have hm := i.isLt
  have hG := g.isLt
  have gm : G ≤ m * G := by
    simpa using Nat.mul_le_mul_right G (show 1 ≤ m by omega)
  have pos : 0 < G * m := Nat.mul_pos (by omega) (by omega)
  calc
    jitter g i ≤ (2 * (m * G)) * i.val :=
      Nat.mul_le_mul_right i.val (by omega)
    _ < (2 * (m * G)) * m :=
      Nat.mul_lt_mul_of_pos_left i.isLt (by rw [Nat.mul_comm m G]; omega)
    _ = 2 * G * m^2 := by ring

theorem jitter_mono {G m : ℕ} (g : Fin G) :
    StrictMono (jitter (m := m) g) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (show i.val < j.val from hij) (Nat.succ_pos _)

/-- Within any fixed pair of groups, no two ordered pairs give equal
differences. The low digit in base mG + g + 1 determines the upper index. -/
theorem jitter_unique {G m : ℕ} (g h : Fin G) (gh : g.val < h.val)
    (i j u v : Fin m)
    (eq : jitter h j + jitter g u = jitter h v + jitter g i) :
    i = u ∧ j = v := by
  let a := m * G + g.val + 1
  let b := h.val - g.val
  have bp : 0 < b := Nat.sub_pos_of_lt gh
  have small (z : Fin m) : b * z.val < a := by
    have bd := Nat.mul_le_mul (show b ≤ G by unfold b; omega) z.isLt.le
    rw [Nat.mul_comm G m] at bd
    unfold a
    omega
  have split (z : Fin m) : jitter h z = a * z.val + b * z.val := by
    rw [← Nat.add_mul, show a + b = m * G + h.val + 1 by unfold a b; omega]
    rfl
  rw [split j, split v] at eq
  change a * j.val + b * j.val + a * u.val =
    a * v.val + b * v.val + a * i.val at eq
  have smallj := small j
  have smallv := small v
  have sums : j.val + u.val = v.val + i.val := by
    rcases lt_trichotomy (j.val + u.val) (v.val + i.val) with lt | same | gt
    · have le := Nat.mul_le_mul_left a (show j.val + u.val + 1 ≤ v.val + i.val from lt)
      simp only [Nat.mul_add, Nat.mul_one] at le
      omega
    · exact same
    · have le := Nat.mul_le_mul_left a (show v.val + i.val + 1 ≤ j.val + u.val from gt)
      simp only [Nat.mul_add, Nat.mul_one] at le
      omega
  have high := congrArg (a * ·) sums
  simp only [Nat.mul_add] at high
  have low : j.val = v.val := Nat.eq_of_mul_eq_mul_left bp (by omega)
  exact ⟨Fin.ext (by omega), Fin.ext low⟩

end Erdos287.Scheme7
