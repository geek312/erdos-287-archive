import Erdos287.Scheme16SmallCRT
import Erdos287.Scheme16SmallMean
import Erdos287.Scheme16RootWeights

/-! The small part of splitBlock, uniformly for all admissible root arrays.
The estimate holds without restricting to a dyadic slice of the q variable. -/
namespace Erdos287.Scheme16Small
open Finset Real Filter OAI.LargePrimeGaps
open ArithmeticFunction hiding log
open Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift Scheme13RootReindex
open Scheme13Mertens Scheme15Poly Scheme15Spectral
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X F r q : ℕ} {β α t : ℝ}

theorem modulus_range (xp : 0 < X) (fx : (F:ℝ) ≤ (X:ℝ)^(t/2))
    (qq : (q:ℝ) ≤ level α X) (rr : (r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t)) :
    F*(q*r) ≤ ⌊(X:ℝ)^((1:ℝ)/2-α-t/2)⌋₊ := by
  have h : 0 < (X:ℝ) := by positivity
  apply Nat.le_floor
  push_cast
  unfold level at qq
  refine (mul_le_mul fx (mul_le_mul qq rr.le (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add h,← Real.rpow_add h]
  exact le_of_eq (congrArg (fun z : ℝ => (X:ℝ)^z) (by unfold Scheme15Poly.i;ring))

theorem unconditional_small_moduli_Z0_bound (p : Strip β α t) (sys : System B P) (fixed : 2 ≤ B none * P)
    (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g → MainWeight (level β X) f →
      |splitBlock B none (some none) P X V g β f true α t| ≤ C*X/(log X)^a := by
  have ht : 1/2-α-t/2 < 1/2 := by linarith [p.ap,p.tp]
  obtain ⟨C,cp,bv⟩ := weighted_mangoldt ht a (k+5)
  have rise := (tendsto_rpow_atTop (half_pos p.tp)).comp tendsto_natCast_atTop_atTop
  refine ⟨C,cp,?_⟩
  filter_upwards [bv,rise.eventually_ge_atTop ((B none*P:ℕ):ℝ),eventually_gt_atTop 0]
    with X bound fx xp V g f good main
  refine le_trans ?_ bound
  refine Scheme16Root.sum_by_modulus sys fixed good main
    (fun _ => NNReal.coe_nonneg _) ?_
  intro w hw r hr rr
  rw [if_pos (modulus_range xp fx (good w hw).2.1 rr)]
  exact expanded_bound sys (by simp) (good w hw).1 (mem_Icc.mp hr).1

end
end Erdos287.Scheme16Small
