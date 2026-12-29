import Erdos287PrimeTheory.EbadiAverages
import Erdos287PrimeTheory.Scheme17MovingAggregate

/-! Summing the four model contributions from the two moving-interval estimates. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

open scoped Topology
open Moving

theorem Moving.Geometry.of_classical {N J : ℕ} {C : Cut} (hn : 1 ≤ N)
    (hu : C.U = ⌊(N:ℝ)^(1/10000:ℝ)⌋₊)
    (hw : 0 ≤ C.W) (hs : 0 ≤ C.S)
    (hsmall : C.W ≤ (N:ℝ)^(9/10:ℝ)) (hlarge : (N:ℝ) ≤ C.W*C.S)
    (shells : ∀ D r, Pieces N J (C.shell D r))
    (cut : ∀ D r s : ℕ, C.shell D r s → (r:ℝ) ≤ (N:ℝ)^(1/4:ℝ)) :
    Geometry N J C := by
  have nr : (1:ℝ) ≤ N := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le nr
  refine ⟨?_,?_,hw,hs,hsmall,hlarge,fun D r _ _ _ _ _ => shells D r,?_⟩
  · rw [hu]
    exact Nat.le_floor (by simpa using one_le_rpow nr (by norm_num : (0:ℝ) ≤ 1/10000))
  · rw [hu]
    exact (Nat.floor_le (by positivity)).trans (rpow_le_rpow_of_exponent_le nr (by norm_num))
  intro D r s _ ds _ _ _ _ _ mem
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul ds (cut D r s mem) (Nat.cast_nonneg _) (by positivity))
  rw [← rpow_add pos]
  exact rpow_le_rpow_of_exponent_le nr (by norm_num)

variable {c : ℝ} {J K : ℕ} {C : ℕ → Cut} {w : ℕ → ℕ → ℝ}

/-- Arbitrary logarithmic saving on each removed sum itself. -/
theorem moving_removed_negligible (dist : MovingIntervals c)
    (small : MovingCoprime (fun N => (C N).U))
    (geo : ∀ᶠ N : ℕ in atTop, Geometry N J (C N))
    (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N))
    (f : Cut → ℕ → ℕ → ℤ) (use : f ∈ [typeI,smallProduct,longTail,shells]) :
    negligible (rhoTerm (fun N => Icc 1 N) c C w f) := by
  apply absorb (cost J) (2 + (2:ℕ)^(K+1))
  intro B
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [dist (901/1000) (by norm_num) (by norm_num) (B+1),small B,geo,weights,
      eventually_ge_atTop 1,(tendsto_log_atTop.comp t).eventually_ge_atTop 1,big_gain B]
    with N dis mu geom coeff npos hl large
  exact aggregate geom (B:=B) ⟨npos,hl,geom.Usize,large,dis,mu⟩ coeff f use

/-- For the old interface the entire term is now a proved negligible error.
The zero coefficients require no extra assertion about discrepancy. -/
theorem moving_four_tests (dist : MovingIntervals c)
    (small : MovingCoprime (fun N => (C N).U))
    (geo : ∀ᶠ N : ℕ in atTop, Geometry N J (C N))
    (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) :
    FourTests (fun N => Icc 1 N) c C w := by
  intro f use
  have h := moving_removed_negligible dist small geo weights f use
  refine ⟨1/2,by norm_num,by norm_num,fun _ _ => 0,_,0,h,?_⟩
  exact Eventually.of_forall fun N => by simp

theorem moving_parity_saturation (dist : MovingIntervals c)
    (small : MovingCoprime (fun N => (C N).U))
    (geo : ∀ᶠ N : ℕ in atTop, Geometry N J (C N))
    (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) :
    negligible (rhoGap (fun N => Icc 1 N) c C w) :=
  parity_residual_small (vertical_of_moving dist) (moving_four_tests dist small geo weights)

theorem moving_four_averages (dist : MovingIntervals c)
    (small : MovingCoprime (fun N => (C N).U))
    (geo : ∀ᶠ N : ℕ in atTop, Geometry N J (C N))
    (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) (B : ℕ) :
    let g := rhoGap (fun N => Icc 1 N) c C w
    let f := normalized g B
    Tendsto f atTop (𝓝 0) ∧ ¬SmoothGain g ∧
    Tendsto (fun n : ℕ => (n⁻¹:ℝ) * ∑ i ∈ range n, f i) atTop (𝓝 0) ∧
    Tendsto (logMean f) atTop (𝓝 0) :=
  parity_four_averages (vertical_of_moving dist) (moving_four_tests dist small geo weights) B

end
end Erdos287PrimeTheory.Fusion
