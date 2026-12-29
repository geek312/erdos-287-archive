import Erdos287PrimeTheory.Scheme19ActualCut
import Erdos287PrimeTheory.Scheme19ActualRows

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen
variable {N D r m K : ℕ}

theorem small_narrow (s : Predicates) (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, narrow N (w N) (selectedSmall s N) := by
  filter_upwards [small_level s] with N u
  intro D r _ _ _ b
  exact b.2.trans u

theorem low_narrow (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, narrow N (low w N) (selectedI N) := by
  filter_upwards [typeI_level] with N u
  intro D r _ _ ne b
  have c : (D:ℝ) ≤ ceilingD N := by
    by_contra h
    exact ne (if_neg h)
  rw [Nat.cast_mul]
  exact (mul_le_mul c (Nat.cast_le.mpr b) (by positivity) (by unfold ceilingD;positivity)).trans u

theorem low_bounded {w : ℕ → ℕ → ℝ} (h : divisorWeights N K (w N)) :
    divisorWeights N K (low w N) := by
  intro D hd
  unfold low
  split
  · exact h _ hd
  · rw [abs_zero];unfold tau; positivity

theorem last_long (l : Limits N (cutU N) 0)
    (ge : N ≤ m) (dm : D ∣ m) (dr : r ∣ m/D)
    (h : ((D*r:ℕ):ℝ) ≤ far N) : cutU N < m/D/r := by
  have eq : D*r*(m/D/r) = m := by rw [mul_assoc,Nat.mul_div_cancel' dr,Nat.mul_div_cancel' dm]
  by_contra! b
  exact ((l.product_cap h).trans_le ge).not_ge
    (eq.symm.trans_le (Nat.mul_le_mul_left (D*r) b))

theorem small_rewrite (s : Predicates) (l : Limits N (cutU N) 0)
    (cap : (actualCut s N).W ≤ far N) (ge : N ≤ m) (hd : D ∣ m) :
    smallProduct (actualCut s N) D (m/D) =
      selectedShort (cutU N) (selectedSmall s N) D (m/D) := by
  rw [smallProduct,block_formula _ l.u,selectedShort]
  apply sum_congr rfl
  intro r hr
  unfold selected
  by_cases b : selectedSmall s N D r
  · have a := last_long l ge hd (Nat.mem_divisors.mp hr).1 (b.2.trans cap)
    rw [if_pos ⟨b.1,a,b.2⟩,if_pos b]
    change μ r * -short (cutU N) (m/D/r) = -(μ r)*short (cutU N) (m/D/r)
    ring
  rw [if_neg (fun h => b ⟨h.1,h.2.2⟩),if_neg b]

theorem low_rewrite (s : Predicates) (l : Limits N (cutU N) 0)
    (cap : ceilingD N * cutU N ≤ far N) (ge : N ≤ m) (hd : D ∣ m) (lo : (D:ℝ) ≤ ceilingD N) :
    typeI (actualCut s N) D (m/D) = selectedShort (cutU N) (selectedI N) D (m/D) := by
  rw [typeI,initial_formula,selectedShort]
  apply sum_congr rfl
  intro r hr
  change initial (cutU N) r (m/D/r) =
    if selectedI N D r then -(μ r) * short (cutU N) (m/D/r) else 0
  by_cases b : r ≤ cutU N
  · have les : ((D*r:ℕ):ℝ) ≤ far N := by
      rw [Nat.cast_mul]
      exact (mul_le_mul lo (Nat.cast_le.mpr b) (by positivity) (by unfold ceilingD; positivity)).trans cap
    have a := last_long l ge hd (Nat.mem_divisors.mp hr).1 les
    have one : m/D/r ≠ 1 := by have := l.u; omega
    rw [if_pos (show selectedI N D r from b)]
    simp [initial,smallMu,b,one]
  rw [if_neg (show ¬selectedI N D r from b)]
  simp [initial,smallMu,b]

theorem weighted_replacement (w : ℕ → ℝ) (f g : ℕ → ℕ → ℤ)
    (eq : ∀ D, D ∣ m → w D ≠ 0 → f D (m/D) = g D (m/D)) :
    applyRow w f m = applyRow w g m := by
  unfold applyRow
  apply sum_congr rfl
  intro D hd
  by_cases z : w D = 0
  · simp [z]
  rw [eq D (Nat.mem_divisors.mp hd).1 z]

theorem small_to_strip (s : Predicates) (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, term (actualCut s) w smallProduct N =
      stripSum N (cutU N) (rowWeight (w N) (selectedSmall s N)) := by
  filter_upwards [limits_eventual 0,small_level s,small_narrow s w] with N l h n
  rw [←weighted_to_strip (cutU N) (by have := l.pos;omega) n]
  apply sum_congr rfl
  intro q hq
  exact weighted_replacement _ _ _ (fun _ hd _ => small_rewrite s l h (companion_range hq).1 hd)

theorem low_to_strip (s : Predicates) (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, term (actualCut s) (low w) typeI N =
      stripSum N (cutU N) (rowWeight (low w N) (selectedI N)) := by
  filter_upwards [limits_eventual 0,typeI_level,low_narrow w] with N l h n
  rw [←weighted_to_strip (cutU N) (by have := l.pos;omega) n]
  apply sum_congr rfl
  intro q hq
  apply weighted_replacement
  intro D hd ne
  exact low_rewrite s l h (companion_range hq).1 hd (le_of_not_gt fun a => ne (if_neg a.not_ge))

end
end Erdos287PrimeTheory.Scheme19Actual
