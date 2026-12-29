import Erdos287PrimeTheory.Scheme19ActualParameters

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen

abbrev Predicates := ℕ → ℕ → ℕ → ℕ → Prop

def actualCut (s : Predicates) (N : ℕ) : Cut where
  U := cutU N
  W := 2*(2*(N:ℝ))^(1/2-4/10000:ℝ)
  S := (2*(N:ℝ))^(1/2+4/10000:ℝ)
  shell := s N

def ceilingD (N : ℕ) := (2*(N:ℝ))^(1/2-6/10000:ℝ)
def low (w : ℕ → ℕ → ℝ) (N D : ℕ) := if (D:ℝ) ≤ ceilingD N then w N D else 0
def high (w : ℕ → ℕ → ℝ) (N D : ℕ) := if ceilingD N < D then w N D else 0
def selectedI (N : ℕ) (_D r : ℕ) := r ≤ cutU N
def selectedSmall (s : Predicates) (N D r : ℕ) := cutU N < r ∧ smallP (actualCut s N) D r

variable {N D r m q : ℕ}

theorem companion_range (h : q ∈ band N) : N ≤ companion q ∧ companion q < 2*N := by
  have l := mem_Ioc.mp (mem_filter.mp h).1
  unfold companion; omega

theorem tail_empty (C : Cut) (mu : m ≤ 2*N) (w : 0 ≤ C.W) (s : 0 ≤ C.S)
    (ws : (2:ℝ)*N ≤ C.W*C.S) (dv : D ∣ m) : longTail C D (m/D) = 0 := by
  unfold longTail block
  apply sum_eq_zero
  intro x hx
  apply if_neg
  rintro ⟨l,h⟩
  unfold smallP at l
  have a := not_le.mp l
  have p := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hx).1).1
  have z : D*x.1*x.2 = m := by rw [mul_assoc,p,Nat.mul_div_cancel' dv]
  have g : ((D*x.1:ℕ):ℝ)*x.2 ≤ 2*N := by exact_mod_cast (z.trans_le mu)
  exact (lt_irrefl _) ((mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a.le h
    s (lt_of_le_of_lt w a)).trans_le (g.trans ws))

theorem actual_tail_zero (s : Predicates) (w : ℕ → ℕ → ℝ) (N : ℕ) :
    term (actualCut s) w longTail N = 0 := by
  apply sum_eq_zero
  intro q hq
  obtain ⟨_,up⟩ := companion_range hq
  have mp : 0 < companion q := by have := (mem_filter.mp hq).2.pos;unfold companion;omega
  have ws : (2:ℝ)*N ≤ (actualCut s N).W*(actualCut s N).S := by
    have np : 0 < N := by omega
    unfold actualCut
    dsimp only
    rw [mul_assoc,←rpow_add (by positivity),
      show (1/2-4/10000:ℝ)+(1/2+4/10000) = 1 by norm_num,rpow_one]
    linarith
  unfold applyRow
  apply sum_eq_zero
  intro D hd
  rw [tail_empty _ up.le (by unfold actualCut; dsimp only; positivity) (by unfold actualCut; dsimp only; positivity) ws (Nat.mem_divisors.mp hd).1]
  simp

theorem actual_tail_negligible (s : Predicates) (w : ℕ → ℕ → ℝ) :
    negligible (term (actualCut s) w longTail) := by
  intro B c cp
  exact Eventually.of_forall fun N => by rw [actual_tail_zero,abs_zero,zero_mul];positivity

theorem small_level (s : Predicates) :
    ∀ᶠ N : ℕ in atTop, (actualCut s N).W ≤ far N := by
  filter_upwards [eventual_power_compare (C:=(2:ℝ)*2^(1/2-4/10000:ℝ))
    (show (1/2-4/10000:ℝ) < 4997/10000 by norm_num)] with N n
  unfold actualCut far
  dsimp only
  rw [mul_rpow (by norm_num) (by positivity),←mul_assoc]
  exact n

theorem typeI_level : ∀ᶠ N : ℕ in atTop, ceilingD N * cutU N ≤ far N := by
  filter_upwards [eventual_power_compare (C:=(2:ℝ)^((1/2-6/10000:ℝ)+1/10000))
    (show (1/2-6/10000:ℝ)+1/10000 < 4997/10000 by norm_num),eventually_gt_atTop 0] with N n np
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ (2*(N:ℝ))^(1/10000:ℝ)))
    (show 0 ≤ ceilingD N by unfold ceilingD; positivity))
  unfold ceilingD
  rw [←rpow_add (by positivity),mul_rpow (by norm_num) (by positivity)]
  exact n

end
end Erdos287PrimeTheory.Scheme19Actual
