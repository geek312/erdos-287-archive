import Erdos287.Scheme15FiberWeights

/-! Exact Fourier separation with bounded short factors. The coefficient
mass is uniform over all dyadic or consecutive product windows. -/
namespace Erdos287.Scheme15Repair
open Finset ZMod

theorem finite_fourier_separation (X L U : ℕ) (hLU : L ≤ U) :
    ∃ (w : ZMod (2*X+1) → ℂ) (f g : ZMod (2*X+1) → ℕ → ℂ),
      (∑ h, ‖w h‖) ≤ 4*(1 + Real.log (2*X+1 : ℕ)) ∧
      (∀ h r, ‖f h r‖ ≤ 1) ∧ (∀ h s, ‖g h s‖ ≤ 1) ∧
      ∀ r s : ℕ, r ≤ X → 0 < s →
        (if L < r*s ∧ r*s ≤ U then (1:ℂ) else 0) = ∑ h, w h * f h r * g h s := by
  refine ⟨fun h => 2*boxWeight X h, boxLeft X,
    fun h s => (boxRight X h U s - boxRight X h L s)/2,?_,?_,?_,?_⟩
  · simp only [norm_mul,Complex.norm_ofNat,← Finset.mul_sum]
    linarith [boxWeight_sum X]
  · intro h r
    exact (character_unit _).le
  · intro h s
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    exact (norm_sub_le _ _).trans (by simp [boxRight]; norm_num)
  · intro r s hr hs
    rw [product_window_separation hr hs hLU]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

end Erdos287.Scheme15Repair
