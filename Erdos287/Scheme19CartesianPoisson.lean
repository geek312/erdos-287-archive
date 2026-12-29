import Erdos287.Scheme19CartesianAP
import Erdos287.Scheme18PoissonCombined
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

open Scheme18Poisson

def padded (S : Finset ℕ) (a : ℕ → ℂ) (m : ℤ) : ℂ :=
  if m ∈ S.image (fun n : ℕ => (n:ℤ)) then a m.natAbs else 0

def sampleLoss (S : Finset ℕ) (a : ℕ → ℂ) (F : Fibre) :=
  ∑ m ∈ F.support with m ≡ F.a [ZMOD (F.modulus:ℤ)],
    ‖padded S a m - (roughWeight (divs F.primes m):ℂ) * F.f ((m:ℝ)/F.scale)‖

def Prepared (S : Finset ℕ) (D h : ℕ) (F : Fibre) (L W : ℝ) : Prop :=
  Controlled F L W ∧ F.a = (h:ℤ) ∧ F.modulus = D ∧
    S.image (fun n : ℕ => (n:ℤ)) ⊆ F.support

theorem sharp_loss {S : Finset ℕ} {D h : ℕ} {F : Fibre} {L W : ℝ} (a : ℕ → ℂ)
    (cert : Prepared S D h F L W) :
    ‖sharp S a D h - raw F‖ ≤ sampleLoss S a F := by
  have e : sharp S a D h = ∑ m ∈ F.support,
      if m ≡ F.a [ZMOD (F.modulus:ℤ)] then padded S a m else 0 := by
    rw [←sum_subset cert.2.2.2]
    · rw [sum_image (fun _ _ _ _ u => Int.ofNat_inj.mp u)]
      refine sum_congr rfl fun m hm => ?_
      simp only [cert.2.1,cert.2.2.1,Int.natCast_modEq_iff,padded,
        mem_image_of_mem (fun n : ℕ => (n:ℤ)) hm,if_true,Int.natAbs_natCast]
    · intro m _ hm
      simp only [padded,if_neg hm,ite_self]
  rw [e,raw,sieve,←sum_sub_distrib,sampleLoss,sum_filter]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun m _ => ?_
  split <;> simp

def lineCost (S : Finset ℕ) (a : ℕ → ℂ) (F : Fibre) (L W : ℝ) (d : ℕ) :=
  sampleLoss S a F + costCap F L W d

theorem sharp_spectral {S : Finset ℕ} {D h : ℕ} {F : Fibre} {L W : ℝ}
    (a : ℕ → ℂ) (cert : Prepared S D h F L W) (hl : 1 ≤ L) (hw : 0 < W)
    {d : ℕ} (hd : 1 ≤ d) :
    ‖sharp S a D h - spectral F ⌊L^(1/3:ℝ)⌋₊‖ ≤ lineCost S a F L W d := by
  obtain ⟨v,cut,cap⟩ := cert.1
  exact (norm_sub_le_norm_sub_add_norm_sub _ (raw F) _).trans
    (add_le_add (sharp_loss a cert)
      ((fibre_poisson F v _ hd).trans (price_subpower F hl hw cut v.2.2.2.1 v.2.2.2.2.1 cap d)))

/-- Type I in one chosen coordinate. Both the cost of smoothing the sharp
weight and the Fourier truncation price are retained for every residue. -/
theorem mode_poisson {i : Fin 8} {b : Tuple} {U d : ℕ} {L W : ℝ}
    (good : GoodRoots B none (some none) P X α V g) (fix : 2 ≤ B none*P)
    (x y : ℕ → ℂ) (F : LineLabel → ℕ → Fibre) (hl : 1 ≤ L) (hw : 0 < W) (hd : 1 ≤ d)
    (cert : ∀ z ∈ lineLabels X j b U V i, ∀ h ∈ range (lineModulus B P z),
      Prepared (lineSites X j b i) (lineModulus B P z) h (F z h) L W) :
    ‖mode B P X V g α t j b U x y -
      ∑ z ∈ lineLabels X j b U V i, ∑ h ∈ range (lineModulus B P z),
        lineResidue B P X α t i z h * spectral (F z h) ⌊L^(1/3:ℝ)⌋₊‖ ≤
    ∑ z ∈ lineLabels X j b U V i, ∑ h ∈ range (lineModulus B P z),
      ‖lineResidue B P X α t i z h‖ *
        lineCost (lineSites X j b i) (lineWeight X g i x y z) (F z h) L W d := by
  rw [mode_axis U b i,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun z hz => ?_
  rw [line_progressions x y (mem_product.mp (mem_product.mp hz).2).2
      (line_modulus_pos good fix hz),←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun h hh => ?_
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (sharp_spectral _ (cert z hz h hh) hl hw hd) (norm_nonneg _)

end
end Erdos287.Scheme19Rect
