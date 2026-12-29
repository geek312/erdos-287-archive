import Erdos287.Scheme17ThirteenBounds

/-! The mean and pair constants in the tuned thirteen-row trial. -/
namespace Erdos287.Scheme17ThirteenAnalytic
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme5 Scheme9Isolation Scheme11Grouped Scheme11GroupLimits Scheme12Relative
open Scheme12ExplicitFar Scheme17ThirteenFarCDF
open Scheme17ThirteenFrame Scheme17ThirteenGrowth Scheme17ThirteenBoxLaw Scheme17ThirteenNormalizers Scheme13BasicRows
open Scheme17ThirteenBill Scheme17ThirteenTruncation Scheme17ThirteenFarPresieve Scheme13System
open Scheme17ThirteenSiteBounds Scheme13SparseLayouts Scheme17ThirteenDimensions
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

/- The error scale inherited from the local model is 30 parts per million.
One additional part covers the analytic terms. This avoids inflating
the relative loss to 100 parts per million in the three-hit trial. -/
def precision : ℝ := 31/1000000
def adjusted (p : ℝ) := (1-2*precision)*p

section
variable {H W X p g b D B : ℝ}

theorem sharp_mass_margin (hp : 0 < H) (hb : 0 < B)
    (lo : (1-ε)*B ≤ D) (hi : D ≤ (1+ε)*B) (err : |W-D/B*H| ≤ τ*H) :
    |W/H-1| ≤ precision ∧ (1-precision)*H ≤ W ∧ W ≤ (1+precision)*H ∧ 0 < W := by
  have a := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mpr lo) hp.le
  have z := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hi) hp.le
  obtain ⟨l,u⟩ := abs_le.mp err
  unfold ε at a z
  unfold τ at l u
  unfold precision
  refine ⟨abs_le.mpr ⟨?_,?_⟩,by linarith,by linarith,by linarith⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]; linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]; linarith

theorem sharp_single_margin (hh : 0 < H) (hx : 0 < X) (hx₁ : 1 ≤ X*p) (hb : 0 < B)
    (lo : (1-ε)*B ≤ D) (err : D/B*(X*p*H) ≤ (1+τ)*X*W + τ*H) :
    (1-precision)*p*H ≤ W := by
  have xp := (zero_le_one.trans hx₁)
  have a := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mpr lo) (mul_nonneg xp hh.le)
  have l := mul_le_mul_of_nonneg_right hx₁ hh.le
  unfold ε at a
  unfold τ at err
  unfold precision
  apply le_of_mul_le_mul_left _ hx
  linarith only [a,l,err,hh]

theorem sharp_pair_margin (hh : 0 < H) (hx : 0 < X) (hx₂ : 1 ≤ X*p^2) (hb : 0 < B)
    (bb : 0 < b) (bc : b ≤ 1) (hg : (1-τ)*b/2 ≤ g)
    (hi : D ≤ (1+ε)*B) (err : X*W ≤ D/B*(X*p^2*H)/g + τ*H) :
    W ≤ (2/b)*(1+precision)*p^2*H := by
  let t := X*p^2*H
  have ht : H ≤ t := by simpa [t] using mul_le_mul_of_nonneg_right hx₂ hh.le
  have ht' := hh.trans_le ht
  have gl : 0 < (1-τ)*b/2 := by unfold τ; positivity
  have a : D/B*t/g ≤ (1+ε)*t/((1-τ)*b/2) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hi) ht'.le)
        (gl.le.trans hg)).trans (div_le_div_of_nonneg_left (by unfold ε; positivity) gl hg)
  have l : τ*H ≤ τ*t/b := by
    rw [le_div_iff₀ bb]
    exact (mul_le_of_le_one_right (by unfold τ; positivity) bc).trans
      (mul_le_mul_of_nonneg_left ht (by unfold τ; positivity))
  apply le_of_mul_le_mul_left _ hx
  refine err.trans ((add_le_add a l).trans ?_)
  rw [show X*(2/b*(1+precision)*p^2*H) = 2*(1+precision)*t/b by unfold t; ring]
  unfold τ ε precision
  field_simp
  linarith

theorem sharp_single_proportion {S : ℝ} (hp : 0 < p) (hh : 0 < H) (hu : W ≤ (1+precision)*H)
    (hs : (1-precision)*p*H ≤ S) : adjusted p * W ≤ S := by
  unfold adjusted precision at *
  linarith only [hs,mul_le_mul_of_nonneg_left hu hp.le,mul_pos hp hh]

end

variable {H W X p g : ℝ} {R : ℕ}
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
  normalizer : (1-τ)*(4804/10000)/2 ≤ g
  mean_lower : 76792/1000 ≤ (R:ℝ)*m*p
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
    ControlledMoments (76786/1000) (4163972/1000000) S w (Scheme11GroupLimits.count A) := by
  have hp : 0 < p := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h.first_size) h.log_pos.le
  have hb : (0:ℝ) < 4804/10000 := by norm_num
  obtain ⟨b₀,b₁,b₂⟩ := h.ref_pos
  obtain ⟨_,lo,hi,wi⟩ := sharp_mass_margin h.scale b₀ h.mass_model.1 h.mass_model.2 h.mass_error
  refine controlled_of_localized (α:=adjusted p) (by norm_num) (by norm_num) ⟨wi,?_,?_,?_⟩
  · unfold adjusted precision
    linarith only [h.mean_lower]
  · exact fun a i => sharp_single_proportion hp h.scale hi
      (sharp_single_margin h.scale h.log_pos h.first_size b₁ (h.single_model a i) (h.single_error a i))
  · intro a i j ne
    have up := sharp_pair_margin h.scale h.log_pos h.pair_size b₂ hb (by norm_num) h.normalizer
      (h.pair_model a i j ne) (h.pair_error a i j ne)
    have l := mul_le_mul_of_nonneg_left lo (sq_nonneg p)
    have k := mul_pos (sq_pos_of_pos hp) h.scale
    unfold adjusted precision at *
    linarith only [l,k,up]

def BoxWeights (U : Fin R × Fin m → ℕ) (N : ℕ) : Prop :=
  ∃ (w : ℕ → ℝ) (H p g B₀ B₁ B₂ D₀ : ℝ)
    (D₁ : Fin R → Fin m → ℝ) (D₂ : Fin R → Fin m → Fin m → ℝ),
    (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
    BoxEstimates U (sampleWindow N) w H (Real.log N) p g B₀ B₁ B₂ D₀ D₁ D₂

variable {C h : ℝ} {n k J N x₀ : ℕ} {U : Fin R × Fin n → ℕ}

abbrev GridIndex (R n : ℕ) := Fin R × Fin n

theorem hit_prime (A : GridIndex R n → ℕ) (z : ℕ) (a : Fin R) (i : Fin n) :
    (hit A z a i : ℝ) = prime (form A (a,i) z) := by
  by_cases hp : (A (a,i)*z+1).Prime <;> simp [hit,prime,form,hp]

theorem card_grid (n : ℕ) : Fintype.card (GridIndex R n) = R*n := by
  simp [GridIndex]

theorem ratio_floor {P : ℕ} (f : Frame (Fintype.card (GridIndex R n)) P N h W) :
    (1-τ)*(4804/10000)/2 ≤ sieveMass P (radius N)/(residueDensity P * log N) := by
  have a := mass_lower f.nn f.pos f.pre f.onset (by norm_num : (447:ℝ)/1000 ≤ 4804/10000)
  rw [cdf,show (4804:ℝ)/10000/2 = 4804/20000 by norm_num] at a
  exact a


end
end Erdos287.Scheme17ThirteenAnalytic
