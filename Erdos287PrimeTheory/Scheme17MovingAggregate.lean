import Erdos287PrimeTheory.Scheme17MovingInitial
import Erdos287PrimeTheory.Scheme17MovingGeometry

/-! Summing the estimates over the actual divisor rows and sieve weights. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {N J B D K : ℕ} {c : ℝ} {C : Cut} {w : ℕ → ℝ}

structure Weights (N K : ℕ) (w : ℕ → ℝ) : Prop where
  support : ∀ D ∈ Icc 1 N, w D ≠ 0 → (D:ℝ) ≤ (N:ℝ)^(4/7:ℝ)
  bound : ∀ D ∈ Icc 1 N, |w D| ≤ (D.divisors.card:ℝ)^K

def cost (J : ℕ) : ℝ := 7 + 3*J

def Plan (c : ℝ) (N J B D : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ F : ℕ → ℕ → ℤ, (∀ k, f k = ∑ r ∈ k.divisors, F r (k/r)) ∧
    ∀ r ∈ Icc 1 N, |column c N (D*r) (F r)| ≤ cost J * gain N B * wt (D*r)

theorem four_plans (h : Geometry N J C) (e : Estimates c N C.U B)
    (dp : 0 < D) (ds : (D:ℝ) ≤ (N:ℝ)^(4/7:ℝ))
    (f : Cut → ℕ → ℕ → ℤ) (use : f ∈ [typeI,smallProduct,longTail,shells]) :
    Plan c N J B D (f C D) := by
  have g := gain_nn (B:=B) e.logBound
  have nn : 7 ≤ cost J := by unfold cost; exact le_add_of_nonneg_right (by positivity)
  have t (r : ℕ) := wt_nonneg (D*r)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at use
  rcases use with rfl|rfl|rfl|rfl
  · refine ⟨initial C.U,initial_formula C.U,?_⟩
    intro r hr
    exact (initial_bound e dp ds (mem_Icc.mp hr).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nn g) (t r))
  · refine ⟨fun r => selectedRow C r (fun _ => smallP C D r),
      fun k => block_formula C h.Upos D k (fun r _ => smallP C D r),?_⟩
    intro r hr
    exact (small_product_bound h e dp (mem_Icc.mp hr).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) g) (t r))
  · refine ⟨fun r => selectedRow C r (fun s => ¬smallP C D r ∧ C.S < s),
      fun k => block_formula C h.Upos D k (fun r s => ¬smallP C D r ∧ C.S < s),?_⟩
    intro r _
    dsimp only
    rw [tail_zero h,abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) g) (t r)
  · refine ⟨fun r => selectedRow C r
      (fun s => ¬smallP C D r ∧ (s:ℝ) ≤ C.S ∧ C.shell D r s),
      fun k => block_formula C h.Upos D k
        (fun r s => ¬smallP C D r ∧ (s:ℝ) ≤ C.S ∧ C.shell D r s),?_⟩
    intro r hr
    apply (shell_bound h e dp ds (mem_Icc.mp hr).1).trans
    unfold cost
    linarith only [mul_nonneg g (t r)]

theorem wt_mul (D r : ℕ) : wt (D*r) ≤ wt D * wt r := by
  rw [wt,wt,wt,Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (Erdos287.Scheme16Div.card_mul_real _ _) (by positivity)

theorem row_bound {f : ℕ → ℤ} (hn : 0 < N) (hl : 1 ≤ log N) (h : Plan c N J B D f) :
    |column c N D f| ≤ cost J * gain N B * (2*log N)^2 * wt D := by
  obtain ⟨F,eq,test⟩ := h
  rw [funext eq,column_divisors]
  have g := gain_nn (B:=B) hl
  have j : 0 ≤ cost J := by unfold cost; positivity
  have wD := wt_nonneg D
  calc
    _ ≤ ∑ r ∈ Icc 1 N, cost J * gain N B * wt D * wt r := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      rw [mul_assoc (cost J * gain N B)]
      exact (test r hr).trans (mul_le_mul_of_nonneg_left (wt_mul D r) (by positivity))
    _ ≤ cost J * gain N B * wt D * (2*log N)^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa [wt] using harmonic_bound 1 hn hl) (by positivity)
    _ = _ := by ring

theorem aggregate (h : Geometry N J C) (e : Estimates c N C.U B) (weights : Weights N K w)
    (f : Cut → ℕ → ℕ → ℤ) (use : f ∈ [typeI,smallProduct,longTail,shells]) :
    |mass (Icc 1 N) c N (applyRow w (f C))| ≤
      cost J * gain N B * (2*log N)^(2 + (2:ℕ)^(K+1)) := by
  rw [mass_columns]
  let R := cost J * gain N B * (2*log N)^2
  have g := gain_nn (B:=B) e.logBound
  have j : 0 ≤ cost J := by unfold cost; positivity
  have rp : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ ∑ D ∈ Icc 1 N, R * ((D.divisors.card:ℝ)^(K+1)/D) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => ?_)
      by_cases z : w D = 0
      · rw [z,zero_mul,zero_mul,abs_zero]; positivity
      have plan := four_plans h e (mem_Icc.mp hd).1 (weights.support D hd z) f use
      have b := row_bound e.pos e.logBound plan
      rw [abs_mul,abs_mul]
      have l := (mul_le_of_le_one_right (abs_nonneg _) (mu_bound D)).trans (weights.bound D hd)
      apply (mul_le_mul l b (abs_nonneg _) (by positivity)).trans
      exact le_of_eq (by unfold R wt; rw [pow_succ]; ring)
    _ ≤ R * (2*log N)^(2^(K+1):ℕ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_bound (K+1) e.pos e.logBound) rp
    _ = _ := by unfold R; rw [pow_add (2*log N) 2,mul_assoc (cost J * gain N B)]

end Moving

end
end Erdos287PrimeTheory.Fusion
