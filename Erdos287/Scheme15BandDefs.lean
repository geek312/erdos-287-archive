import Erdos287.Scheme15ExactCompletionTheorem

/-! Successive dyadic coverage thresholds for the modular rows. -/
namespace Erdos287.Scheme15Band
open Real Filter Finset
noncomputable section

def Cover (p : ℕ) (V : ℝ) : Prop :=
  ∀ x : ZMod p, ∃ S : Finset ℕ, (∀ j ∈ S, V<2*(j:ℝ) ∧ (j:ℝ)≤V) ∧
    ∑ j∈S,(j:ZMod p)⁻¹=x

def F₀ (x : ℝ) := 16*log x*log (log x)*(log (log (log x)))^4
def H₀ (x : ℝ) := (log x)^11
def H₁ (x : ℝ) := 16*log x*(log (log x))^12
def H₂ (x : ℝ) := 16*log x*log (log x)*(log (log (log x)))^13

def Growth (H G : ℝ → ℝ) : Prop :=
  Tendsto H atTop atTop ∧ (∀ᶠ x : ℝ in atTop, log x≤H x ∧
    3*H x ≤ (log x)^((11:ℝ)/10) ∧ ∀ r : ℝ, log x < r → r ≤ 8*log x → G r * r ≤ H x)

def Valid (H : ℝ → ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ℝ, H p ≤ V → V<p → Cover p V

end
end Erdos287.Scheme15Band
