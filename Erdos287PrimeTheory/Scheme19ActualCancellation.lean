import Erdos287PrimeTheory.Scheme19ActualPieces

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen
variable {K : ℕ} {w : ℕ → ℕ → ℝ}

def moderate (K : ℕ) (w : ℕ → ℕ → ℝ) :=
  ∀ᶠ N : ℕ in atTop, divisorWeights N K (w N)

theorem actual_negligible_of_agree {f g : ℕ → ℝ} (h : negligible f)
    (eq : ∀ᶠ N : ℕ in atTop, g N = f N) : negligible g := by
  intro B c cp
  filter_upwards [h B c cp,eq] with N b e
  rwa [e]

theorem actual_small_product (s : Predicates) (b : moderate K w) :
    negligible (term (actualCut s) w smallProduct) := by
  apply actual_negligible_of_agree _ (small_to_strip s w)
  apply actual_rows_negligible (K:=K)
  filter_upwards [b, small_narrow s w] with N g h
  exact rowWeight_light h g

theorem actual_low_typeI (s : Predicates) (b : moderate K w) :
    negligible (term (actualCut s) (low w) typeI) := by
  apply actual_negligible_of_agree _ (low_to_strip s w)
  apply actual_rows_negligible (K:=K)
  filter_upwards [b,low_narrow w] with N g h
  exact rowWeight_light h (low_bounded g)

/-- The two copies of the initial Möbius truncation in the Vaughan identity. -/
def firstAtom (C : Cut) (_D k : ℕ) := 2*smallMu C.U k

def shortSupport (w : ℕ → ℕ → ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∀ D ∈ Icc 1 (2*N), w N D ≠ 0 →
    (D:ℝ) ≤ (2*(N:ℝ))^(4/7:ℝ)

theorem atom_range :
    ∀ᶠ N : ℕ in atTop, (2*(N:ℝ))^(4/7:ℝ)*cutU N < N := by
  filter_upwards [eventually_ge_atTop 1, eventual_power_compare
    (C:=2*2^((4/7:ℝ)+1/10000)) (show (4/7:ℝ)+1/10000 < 1 by norm_num)] with N np h
  have p : 0 < (N:ℝ) := by positivity
  have q : 0 < 2*(N:ℝ) := by positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ (2*(N:ℝ))^(1/10000:ℝ)))
    (rpow_nonneg q.le ((4:ℝ)/7)))
  rw [←rpow_add q,mul_rpow (by norm_num) p.le]
  rw [rpow_one,mul_assoc] at h
  linarith

theorem actual_atom_zero (s : Predicates) (sup : shortSupport w) :
    ∀ᶠ N : ℕ in atTop, term (actualCut s) w firstAtom N = 0 := by
  filter_upwards [atom_range,sup] with N l z
  apply sum_eq_zero
  intro q hq
  obtain ⟨a,b⟩ := companion_range hq
  have mp : 0 < companion q := by have := (mem_filter.mp hq).2.pos; unfold companion; omega
  apply sum_eq_zero
  intro D hd
  by_cases zero : w N D = 0
  · simp [zero]
  have dv := (Nat.mem_divisors.mp hd).1
  have up := z D (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv mp,(Nat.le_of_dvd mp dv).trans b.le⟩) zero
  have small : ¬companion q / D ≤ (actualCut s N).U := by
    intro h
    have cap : (D:ℝ)*((companion q / D:ℕ):ℝ) < (N:ℝ) := lt_of_le_of_lt
      (mul_le_mul up (Nat.cast_le.mpr (show companion q/D ≤ cutU N from h))
        (by positivity) (by positivity)) l
    rw [←Nat.cast_mul,Nat.mul_div_cancel' dv] at cap
    exact (Nat.cast_lt.mp cap).not_ge a
  simp [firstAtom,smallMu,small]

theorem actual_short_atom (s : Predicates) (sup : shortSupport w) :
    negligible (term (actualCut s) w firstAtom) := by
  apply actual_negligible_of_agree (f:=fun _ => 0) _ (actual_atom_zero s sup)
  intro B c cp
  exact Eventually.of_forall fun N => by rw [abs_zero,zero_mul];positivity

theorem typeI_split (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) :
    term (actualCut s) w typeI N = term (actualCut s) (low w) typeI N +
      term (actualCut s) (high w) typeI N := by
  unfold term applyRow
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro D _
  rcases le_or_gt (D:ℝ) (ceilingD N) with h|h
  · simp [low,high,h,not_lt.mpr h]
  · simp [low,high,h,not_le.mpr h]

theorem typeI_from_high (s : Predicates) (b : moderate K w)
    (big : negligible (term (actualCut s) (high w) typeI)) :
    negligible (term (actualCut s) w typeI) :=
  actual_negligible_of_agree (negligible_add (actual_low_typeI s b) big)
    (Eventually.of_forall (typeI_split s w))

end
end Erdos287PrimeTheory.Scheme19Actual
