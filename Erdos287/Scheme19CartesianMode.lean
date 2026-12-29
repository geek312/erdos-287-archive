import Erdos287.Scheme19CartesianCount
import Erdos287.Scheme18HighAssembly
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

open Scheme17Fixed Scheme18Assembly Scheme16Dispersion
variable {b : Tuple} {R S : ℝ} {U : ℕ}

def mode (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (α t : ℝ) (j : ℕ) (b : Tuple) (U : ℕ)
    (x y : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Icc 1 U, ∑ s ∈ Icc 1 U,
    x r * y s * cellKernel B P X V g α t j b (r*s)

attribute [local instance] Scheme18Witness.Separated.inst

def leftMode (D : Separated R S f 0 U) (ℓ : D.I) (h : ZMod (2*U+1)) (r : ℕ) :=
  D.a h r * (D.left ℓ r:ℂ)

def rightMode (D : Separated R S f 0 U) (ℓ : D.I) (h : ZMod (2*U+1)) (s : ℕ) :=
  D.b h s * (D.right ℓ s:ℂ)

def ModeSupported (R : ℝ) (x : ℕ → ℂ) : Prop :=
  ∀ r, ‖x r‖ ≤ 1 ∧ (x r ≠ 0 → (r:ℝ) ≤ R)

theorem mode_support (D : Separated R S f 0 U) (ℓ : D.I) (h : ZMod (2*U+1)) :
    ModeSupported R (leftMode D ℓ h) ∧ ModeSupported S (rightMode D ℓ h) := by
  constructor
  · intro r
    unfold leftMode
    refine ⟨?_,fun e => (D.lc ℓ).1 r (fun n => e (by rw [n];simp))⟩
    rw [norm_mul,Complex.norm_real]
    exact mul_le_one₀ (D.ab h r) (norm_nonneg _) ((D.lc ℓ).2 r)
  · intro s
    unfold rightMode
    refine ⟨?_,fun e => (D.rc ℓ).1 s (fun n => e (by rw [n];simp))⟩
    rw [norm_mul,Complex.norm_real]
    exact mul_le_one₀ (D.bb h s) (norm_nonneg _) ((D.rc ℓ).2 s)

theorem mode_expansion (D : Separated R S f 0 ⌊level β X⌋₊) :
    (cell B P X V g β f α t j b:ℂ) =
      ∑ ℓ, ∑ h, (D.v ℓ:ℂ) * D.w h *
        mode B P X V g α t j b ⌊level β X⌋₊ (leftMode D ℓ h) (rightMode D ℓ h) := by
  rw [cell,←show Ioc 0 ⌊level β X⌋₊ = Icc 1 ⌊level β X⌋₊ by ext;simp;omega,D.exact]
  simp only [mode,Separated.expand,leftMode,rightMode,mul_sum,mul_assoc]

theorem mode_transfer (D : Separated R S f 0 ⌊level β X⌋₊)
    (p : Strip β α t) (xp : 1 ≤ X) (hl : 1 ≤ log X)
    {Y : ℝ} (yn : 0 ≤ Y)
    (bound : ∀ x y, ModeSupported R x → ModeSupported S y →
      ‖mode B P X V g α t j b ⌊level β X⌋₊ x y‖ ≤ Y) :
    |cell B P X V g β f α t j b| ≤ 16*log X * Y := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,mode_expansion D]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ ℓ, |D.v ℓ| * ((∑ h, ‖D.w h‖)*Y))
  · refine sum_le_sum fun ℓ _ => ?_
    rw [sum_mul,mul_sum]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun h _ => ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (bound _ _ (mode_support D ℓ h).1 (mode_support D ℓ h).2) (norm_nonneg _)) (abs_nonneg _)
  rw [←sum_mul]
  apply (mul_le_of_le_one_left (by positivity) D.mass).trans
  exact mul_le_mul_of_nonneg_right (D.wm.trans (mode_mass_cap xp hl p)) yn

end
end Erdos287.Scheme19Rect
