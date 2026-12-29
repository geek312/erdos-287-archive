import Erdos287PrimeTheory.Scheme17ModelIntervals
import Erdos287PrimeTheory.Scheme17Coprime
import Erdos287PrimeTheory.Scheme17MovingParityModel

/-! The classical parity model on [1,N] with the actual Vaughan cutoffs.
The only analytic premise is the polylogarithmic estimate for the ordinary
Mertens function. The other inputs constrain the sieve data. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ErdosSeriesLimit Moving
open scoped Topology

noncomputable section
set_option maxHeartbeats 750000

def classicalCut (shell : ℕ → ℕ → ℕ → ℕ → Prop) (N : ℕ) : Cut where
  U := ⌊(N:ℝ)^(1/10000:ℝ)⌋₊
  W := 2*(N:ℝ)^(1/2-4/10000:ℝ)
  S := (N:ℝ)^(1/2+4/10000:ℝ)
  shell := shell N

/-- Uniform finite interval count in the last variable and the classical
pointwise cutoff on the outer Vaughan factor. -/
def ClassicalShells (J : ℕ) (shell : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ N : ℕ in atTop, (∀ D r, Pieces N J (shell N D r)) ∧
    ∀ D r s, shell N D r s → (r:ℝ) ≤ (N:ℝ)^(1/4:ℝ)

variable {J K : ℕ} {shell : ℕ → ℕ → ℕ → ℕ → Prop} {w : ℕ → ℕ → ℝ}

theorem classical_geometry (sh : ClassicalShells J shell) :
    ∀ᶠ N : ℕ in atTop, Geometry N J (classicalCut shell N) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have grow := (tendsto_rpow_atTop (by norm_num : 0 < (2/5:ℝ))).comp t
  filter_upwards [sh,eventually_ge_atTop 1,grow.eventually_ge_atTop 2] with N hs hn lg
  change 2 ≤ (N:ℝ)^(2/5:ℝ) at lg
  have nr : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le nr
  refine Geometry.of_classical (C:=classicalCut shell N) hn rfl ?_ ?_ ?_ ?_ hs.1 hs.2
  · dsimp [classicalCut]; positivity
  · dsimp [classicalCut]; positivity
  · dsimp [classicalCut]
    refine (mul_le_mul_of_nonneg_right lg (by positivity : 0 ≤ (N:ℝ)^(1/2-4/10000:ℝ))).trans ?_
    rw [← rpow_add np]
    exact rpow_le_rpow_of_exponent_le nr (by norm_num)
  · dsimp [classicalCut]
    rw [mul_assoc,← rpow_add np,show (1/2-4/10000:ℝ)+(1/2+4/10000) = 1 by norm_num,rpow_one]
    linarith

theorem vertical_of_summatoryMobiusPolylog (h : SummatoryMobiusPolylog) :
    Vertical twinPrimeConstant :=
  vertical_of_moving (movingIntervals_of_summatoryMobiusPolylog h)

theorem classical_removed_negligible (h : SummatoryMobiusPolylog)
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N))
    (f : Cut → ℕ → ℕ → ℤ) (use : f ∈ [typeI,smallProduct,longTail,shells]) :
    negligible (rhoTerm (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w f) :=
  moving_removed_negligible (C:=classicalCut shell) (movingIntervals_of_summatoryMobiusPolylog h)
    (movingCoprime_of_summatoryMobiusPolylog h (η:=1/10000) (by norm_num) (by norm_num))
    (classical_geometry sh) weights f use

theorem fourTests_of_summatoryMobiusPolylog (h : SummatoryMobiusPolylog)
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) :
    FourTests (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w :=
  moving_four_tests (C:=classicalCut shell) (movingIntervals_of_summatoryMobiusPolylog h)
    (movingCoprime_of_summatoryMobiusPolylog h (η:=1/10000) (by norm_num) (by norm_num))
    (classical_geometry sh) weights

theorem classical_parity_residual (h : SummatoryMobiusPolylog)
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) :
    negligible (rhoGap (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w) :=
  parity_residual_small (vertical_of_summatoryMobiusPolylog h)
    (fourTests_of_summatoryMobiusPolylog h sh weights)

theorem classical_parity_averages (h : SummatoryMobiusPolylog)
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) (B : ℕ) :
    let g := rhoGap (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w
    let f := normalized g B
    Tendsto f atTop (𝓝 0) ∧ ¬SmoothGain g ∧
    Tendsto (fun n : ℕ => (n⁻¹:ℝ) * ∑ i ∈ range n, f i) atTop (𝓝 0) ∧
    Tendsto (logMean f) atTop (𝓝 0) :=
  parity_four_averages (vertical_of_summatoryMobiusPolylog h)
    (fourTests_of_summatoryMobiusPolylog h sh weights) B

end
end Erdos287PrimeTheory.Fusion
