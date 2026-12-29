import Erdos287.Scheme18WitnessDisintegration
import Erdos287.Scheme17DensityRounding
import Erdos287.Scheme17Double
import Erdos287.Scheme17DoubleShort
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

open Scheme17Double

abbrev Occ := (ℕ × ℕ) × (Σ _ : ℕ, (ℕ × ℕ) × Tuple)
abbrev Outer := (ℕ × ℕ) × ℕ × ℕ
abbrev Group := Finset (Fin 8)

def short (G : Group) (z : Occ) := ∏ k ∈ G, z.2.2.2 k
def long (C : ℕ) (G : Group) (z : Occ) := C * ∏ k ∈ Gᶜ, z.2.2.2 k
def outer (C : ℕ) (G : Group) (z : Occ) : Outer := (z.2.2.1, z.1.2, long C G z)

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}

def occurrences (B : Sites (Fin k) → ℕ) (P X U : ℕ) (V : Finset (ℕ × ℕ))
    (α t : ℝ) (J : ℕ) (b : Tuple) : Finset Occ :=
  ((Icc 1 U ×ˢ Icc 1 U) ×ˢ
    (interior X J).sigma (fun i => V ×ˢ ((live X i).filter (fun v =>
      key (meshCut X J) v = b)))).filter (fun z =>
        active B P α t X z.2.1 z.2.2.1 (z.1.1*z.1.2))

def multiplier (D : Separated R S f 0 U) (l : D.I) (h : ZMod (2*U+1)) (r s : ℕ) : ℂ :=
  (D.v l:ℂ) * D.w h * (D.a h r * D.left l r) * (D.b h s * D.right l s)

def summand (X : ℕ) (D : Separated R S f 0 U) (g : (ℕ × ℕ) → ℝ)
    (l : D.I) (h : ZMod (2*U+1)) (z : Occ) : ℂ :=
  multiplier D l h z.1.1 z.1.2 * (g z.2.2.1 * weight X z.2.2.2)

attribute [local instance] Separated.inst

theorem expansion_occurrences (D : Separated R S f 0 U) :
    D.expand (boxKernel B P X V g α t J b) =
      ∑ l, ∑ h, ∑ z ∈ occurrences B P X U V α t J b, summand X D g l h z := by
  refine sum_congr rfl fun l _ => sum_congr rfl fun h _ => ?_
  rw [occurrences,sum_filter,sum_product,sum_product]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [sum_sigma,boxKernel,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hc : active B P α t X i w (r*s)
  · simp only [hc,if_true,Complex.ofReal_mul,boxMass,Complex.ofReal_sum,mul_sum,
      summand,multiplier]
  · simp [hc]

theorem long_short (G : Group) {z : Occ} (hz : z ∈ occurrences B P X U V α t J b) (C : ℕ) :
    long C G z * short G z = C * (z.2.1+1) := by
  have hh := (mem_sigma.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  have hl := (mem_filter.mp (mem_product.mp hh).2).1
  rw [long,short,mul_assoc,prod_compl_mul_prod,fact_product (mem_filter.mp hl).1]

end
end Erdos287.Scheme18Witness

