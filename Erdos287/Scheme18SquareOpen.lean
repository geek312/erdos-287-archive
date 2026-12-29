import Erdos287.Scheme18SquareOccurrences
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}

variable {ι κ : Type*}

def cross (F : ι → ℂ) (p : ι × ι) := (F p.1 * (starRingEnd ℂ) (F p.2)).re

theorem square_pairs (T : Finset ι) (F : ι → ℂ) :
    ‖∑ x ∈ T, F x‖^2 = ∑ p ∈ T ×ˢ T, cross F p := by
  let w := ∑ x ∈ T, F x
  have e : ‖w‖^2 = (w * (starRingEnd ℂ) w).re := by rw [Complex.mul_conj,
    Complex.ofReal_re,Complex.sq_norm]
  rw [e]
  unfold w
  simp only [map_sum,sum_mul_sum,Complex.re_sum,sum_product,cross]

def pairs [DecidableEq κ] (T : Finset ι) (K : ι → κ) :=
  (T ×ˢ T).filter fun p => K p.1 = K p.2

theorem pair_open [DecidableEq κ] (T : Finset ι) (K : ι → κ)
    (F : ι → ℂ) :
    (∑ o ∈ T.image K, ‖∑ x ∈ T with K x = o, F x‖^2) =
      ∑ p ∈ pairs T K, cross F p := by
  let W := pairs T K
  have h : ∀ p ∈ W, K p.1 ∈ T.image K :=
    fun p hp => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [←sum_fiberwise_of_maps_to h (cross F)]
  refine sum_congr rfl fun o _ => ?_
  rw [square_pairs]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [W,pairs,mem_product,mem_filter]
  constructor
  · exact fun ⟨⟨x,e⟩,y,l⟩ => ⟨⟨⟨x,y⟩,e.trans l.symm⟩,e⟩
  · exact fun ⟨⟨⟨x,y⟩,e⟩,l⟩ => ⟨⟨x,l⟩,y,e.symm.trans l⟩

theorem outer_square [DecidableEq κ] (T : Finset ι) (K : ι → κ)
    (a : κ → ℂ) (F : ι → ℂ) :
    ‖∑ x ∈ T, a (K x) * F x‖^2 ≤
      (∑ o ∈ T.image K, ‖a o‖^2) * ∑ p ∈ pairs T K, cross F p := by
  have e : ∑ x ∈ T, a (K x) * F x =
      ∑ o ∈ T.image K, a o * ∑ x ∈ T with K x = o, F x := by
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem K hx) (fun x => a (K x)*F x)]
    apply sum_congr rfl
    intro o _
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [e,←pair_open]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def outerWeight (D : Separated R S f 0 U) (g : (ℕ × ℕ) → ℝ)
    (l : D.I) (h : ZMod (2*U+1)) (o : Outer) : ℂ :=
  (D.v l:ℂ) * D.w h * (D.b h o.2.1 * D.right l o.2.1) * g o.1

def innerWeight (X : ℕ) (D : Separated R S f 0 U) (l : D.I)
    (h : ZMod (2*U+1)) (z : Occ) : ℂ :=
  (D.a h z.1.1 * D.left l z.1.1) * weight X z.2.2.2

theorem opened_occurrences (G : Group) (D : Separated R S f 0 U) (l : D.I)
    (h : ZMod (2*U+1)) :
    let T := occurrences B P X U V α t J b
    let K := outer (B (some none)) G
    ‖∑ z ∈ T, summand X D g l h z‖^2 ≤
      (∑ o ∈ T.image K, ‖outerWeight D g l h o‖^2) *
      ∑ p ∈ pairs T K, cross (innerWeight X D l h) p := by
  intro T K
  apply le_trans _ (outer_square T K (outerWeight D g l h) (innerWeight X D l h))
  apply le_of_eq
  congr 2
  exact sum_congr rfl fun z _ => by simp only [summand,multiplier,outerWeight,innerWeight,K,outer];ring

end
end Erdos287.Scheme18Witness

