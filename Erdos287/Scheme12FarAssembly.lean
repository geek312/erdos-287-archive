import Erdos287.Scheme12ExplicitFar
import Erdos287.Scheme12Relative

/-! Finite numerical moments on each selected layout imply far isolation.
The initial scale is symbolic. The window estimates remain hypotheses. -/
namespace Erdos287.Scheme12FarAssembly
open Scheme5 Scheme12ExplicitFar Scheme12Relative

variable {d m N N₀ X Y : ℕ}

def slopes (F : Layout d m) (z : Fin 5 × Fin m) : ℕ := F.slope z.1 z.2

/-- The slopes, prime indicators, log scale and finite sample all refer
to this window. The weights may vary with the layout and its scale. -/
def WindowBounds (F : Layout d m) (N : ℕ) : Prop :=
  ∃ (w : ℕ → ℝ) (H p g b δ ℓ B₀ B₁ B₂ D₀ : ℝ)
    (D₁ : Fin 5 → Fin m → ℝ) (D₂ : Fin 5 → Fin m → Fin m → ℝ),
    (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
    Estimates (slopes F) (sampleWindow N) w H (Real.log N) p g b δ ℓ B₀ B₁ B₂ D₀ D₁ D₂

private theorem same_counts (F : Layout d m) : counts F = Scheme11GroupLimits.count (slopes F) := by
  funext n g
  rfl

set_option maxHeartbeats 1300000 in
theorem window_moments (F : Layout d m) (h : WindowBounds F N) :
    ∃ w : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
      ControlledMoments 12 (9/2) (sampleWindow N) w (counts F) := by
  rw [same_counts]
  obtain ⟨w,H,p,g,b,δ,ℓ,B₀,B₁,B₂,D₀,D₁,D₂,hw,hest⟩ := h
  exact ⟨w,hw,controlled_five hest⟩

theorem supply (F : Layout d m) (h : ∀ N ≥ N₀, WindowBounds F N) : Supply F N₀ :=
  fun N hn => window_moments F (h N hn)

/-- The hypotheses include both layout geometry and the estimates
at every scale from the specified onset. -/
theorem far_isolation
    (input : ∀ d, selected d → ∃ (m : ℕ) (F : Layout d m),
      F.D ≤ F.U ∧ 4 ≤ F.U ∧ F.U ≤ tower 5262 ∧
      ∀ N ≥ tower 40000, WindowBounds F N)
    (big : 2^(tower 5263) ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 100*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  refine explicit_isolation ?_ big lo hi ex ey
  intro d hd
  obtain ⟨m,F,hD,hu,hw,h⟩ := input d hd
  exact ⟨m,F,hD,hu,hw,supply F h⟩

end Erdos287.Scheme12FarAssembly
