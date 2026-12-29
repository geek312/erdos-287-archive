import Erdos287PrimeTheory.Scheme18MobiusPrefix
import Erdos287PrimeTheory.Scheme17ParityClosure

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ErdosSeriesLimit Moving
open scoped Topology

noncomputable section
set_option maxHeartbeats 750000

variable {J K : ℕ} {shell : ℕ → ℕ → ℕ → ℕ → Prop} {w : ℕ → ℕ → ℝ}

theorem unconditional_moving_interval_rho_plus : MovingIntervals twinPrimeConstant :=
  movingIntervals_of_summatoryMobiusPolylog summatoryMobiusPolylog

theorem unconditional_vertical :
    Vertical twinPrimeConstant :=
  vertical_of_moving (movingIntervals_of_summatoryMobiusPolylog summatoryMobiusPolylog)

theorem unconditional_classical_removed_negligible
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N))
    (f : Cut → ℕ → ℕ → ℤ) (use : f ∈ [typeI,smallProduct,longTail,shells]) :
    negligible (rhoTerm (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w f) :=
  moving_removed_negligible (C:=classicalCut shell) (movingIntervals_of_summatoryMobiusPolylog summatoryMobiusPolylog)
    (movingCoprime_of_summatoryMobiusPolylog summatoryMobiusPolylog (η:=1/10000) (by norm_num) (by norm_num))
    (classical_geometry sh) weights f use

theorem unconditional_fourTests
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) :
    FourTests (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w :=
  moving_four_tests (C:=classicalCut shell) (movingIntervals_of_summatoryMobiusPolylog summatoryMobiusPolylog)
    (movingCoprime_of_summatoryMobiusPolylog summatoryMobiusPolylog (η:=1/10000) (by norm_num) (by norm_num))
    (classical_geometry sh) weights

theorem unconditional_classical_parity_residual
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) :
    negligible (rhoGap (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w) :=
  parity_residual_small (unconditional_vertical)
    (unconditional_fourTests sh weights)

theorem unconditional_classical_parity_averages
    (sh : ClassicalShells J shell) (weights : ∀ᶠ N : ℕ in atTop, Weights N K (w N)) (B : ℕ) :
    let g := rhoGap (fun N => Icc 1 N) twinPrimeConstant (classicalCut shell) w
    let f := normalized g B
    Tendsto f atTop (𝓝 0) ∧ ¬SmoothGain g ∧
    Tendsto (fun n : ℕ => (n⁻¹:ℝ) * ∑ i ∈ range n, f i) atTop (𝓝 0) ∧
    Tendsto (logMean f) atTop (𝓝 0) :=
  parity_four_averages (unconditional_vertical)
    (unconditional_fourTests sh weights) B

end
end Erdos287PrimeTheory.Fusion
