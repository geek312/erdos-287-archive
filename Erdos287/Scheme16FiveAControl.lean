import Erdos287.Scheme16FiveABounds

/-! Convert the tuned first and pair moments into a positive five-row margin. -/
namespace Erdos287.Scheme16FiveAControl
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme5 Scheme9Isolation Scheme11Grouped Scheme11GroupLimits Scheme12Relative
open Scheme12ExplicitFar Scheme14NineAFarCDF
open Scheme16FiveAFrame Scheme16FiveAGrowth Scheme14NineABoxLaw Scheme16FiveANormalizers Scheme13BasicRows
open Scheme16FiveABill Scheme16FiveATruncation Scheme14NineAFarPresieve Scheme13System
open Scheme16FiveASiteBounds Scheme13SparseLayouts Scheme16FiveADimensions
open scoped Classical

open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section


open private controlled_of_localized LocalizedMoments from Erdos287.Scheme12Relative

variable {H W X p g h : ℝ} {R n N : ℕ}
variable {m : ℕ} {A : Fin R × Fin m → ℕ} {S : Finset ℕ} {w : ℕ → ℝ}

/-- The local means are measured against their positive reference
values. The error hypotheses use the exact reference ratios Xp
and Xp²/g, where g is G/L. Only the required sides of the single
and pair estimates enter the conclusion. -/
structure BoxEstimates (A : Fin R × Fin m → ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (H X p g : ℝ) (B₀ B₁ B₂ D₀ : ℝ)
    (D₁ : Fin R → Fin m → ℝ) (D₂ : Fin R → Fin m → Fin m → ℝ) : Prop where
  scale : 0 < H
  log_pos : 0 < X
  first_size : 1 ≤ X*p
  pair_size : 1 ≤ X*p^2
  normalizer : (1-τ)*(447/1000)/2 ≤ g
  mean_lower : 95875/10000 ≤ (R:ℝ)*m*p
  ref_pos : 0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂
  mass_model : (1-ε)*B₀ ≤ D₀ ∧ D₀ ≤ (1+ε)*B₀
  single_model : ∀ a i, (1-ε)*B₁ ≤ D₁ a i
  pair_model : ∀ a i j, i ≠ j → D₂ a i j ≤ (1+ε)*B₂
  mass_error : |(∑ n ∈ S,w n) - D₀/B₀*H| ≤ τ*H
  single_error : ∀ a i, D₁ a i/B₁*(X*p*H) ≤
    (1+τ)*X * (∑ n ∈ S, w n * (hit A n a i : ℝ)) + τ*H
  pair_error : ∀ a i j, i ≠ j →
    X * (∑ n ∈ S, w n * (hit A n a i : ℝ) * (hit A n a j : ℝ)) ≤
    D₂ a i j/B₂*(X*p^2*H)/g + τ*H

theorem box_control {B₀ B₁ B₂ D₀ : ℝ}
    {D₁ : Fin R → Fin m → ℝ} {D₂ : Fin R → Fin m → Fin m → ℝ}
    (h : BoxEstimates A S w H X p g B₀ B₁ B₂ D₀ D₁ D₂) :
    ControlledMoments (9584/1000) (4478/1000) S w (Scheme11GroupLimits.count A) := by
  have hp : 0 < p := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h.first_size) h.log_pos.le
  have hb : (0:ℝ) < 447/1000 := by norm_num
  obtain ⟨b₀,b₁,b₂⟩ := h.ref_pos
  obtain ⟨_,lo,hi,wi⟩ := mass_margin h.scale b₀ h.mass_model.1 h.mass_model.2 h.mass_error
  refine controlled_of_localized (α:=alpha p) (by norm_num) (by norm_num) ⟨wi,?_,?_,?_⟩
  · unfold alpha e₀
    linarith only [h.mean_lower]
  · exact fun a i => single_proportion hp h.scale hi
      (single_margin h.scale h.log_pos h.first_size b₁ (h.single_model a i) (h.single_error a i))
  · intro a i j ne
    have up := pair_margin h.scale h.log_pos h.pair_size b₂ hb (by norm_num) h.normalizer
      (h.pair_model a i j ne) (h.pair_error a i j ne)
    have l := mul_le_mul_of_nonneg_left lo (sq_nonneg p)
    have k := mul_pos (sq_pos_of_pos hp) h.scale
    unfold alpha e₀ at *
    linarith only [l,k,up]

abbrev GridIndex (R n : ℕ) := Fin R × Fin n

theorem hit_prime (A : GridIndex R n → ℕ) (z : ℕ) (a : Fin R) (i : Fin n) :
    (hit A z a i : ℝ) = prime (form A (a,i) z) := by
  by_cases hp : (A (a,i)*z+1).Prime <;> simp [hit,prime,form,hp]

theorem card_grid (n : ℕ) : Fintype.card (GridIndex R n) = R*n := by
  simp [GridIndex]

theorem ratio_floor {P : ℕ} (f : Frame (Fintype.card (GridIndex R n)) P N h W) :
    (1-τ)*(447/1000)/2 ≤ sieveMass P (radius N)/(residueDensity P * log N) := by
  have a := mass_lower f.nn f.pos f.pre f.onset (by norm_num : (447:ℝ)/1000 ≤ 447/1000)
  rw [cdf,show (447:ℝ)/1000/2 = 447/2000 by norm_num] at a
  exact a

end
end Erdos287.Scheme16FiveAControl
