import Erdos287PrimeTheory.ParityModelObstruction
import Erdos287.Scheme16SmallMean

namespace Erdos287PrimeTheory.Fusion
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

open Erdos287 Filter MeasureTheory Real

theorem negligible_add {f g : ℕ → ℝ} (h : negligible f) (k : negligible g) :
    negligible (fun n => f n + g n) := by
  intro B c hc
  filter_upwards [h B (c/2) (by positivity),k B (c/2) (by positivity),
    eventually_ge_atTop (1:ℕ)] with n a b hn
  have z : 0 ≤ log n ^ B := pow_nonneg (log_nonneg (by exact_mod_cast hn)) _
  linarith [mul_le_mul_of_nonneg_right (abs_add_le (f n) (g n)) z]

def moduli (θ : ℝ) (N : ℕ) :=
  (Icc 1 ⌊(N:ℝ)^θ⌋₊).filter fun d => Odd d ∧ Squarefree d

def verticalError (c : ℝ) (N d : ℕ) :=
  (∑ m ∈ Icc 1 N with d ∣ m, rhoPlus c N m) - (N:ℝ)/(Nat.totient d*log N)

def Vertical (c : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 →
    negligible (fun N => ∑ d ∈ moduli θ N, |verticalError c N d|)

/-- Data needed to apply a vertical discrepancy bound. The main term,
including its cancellation, is separate from equidistribution. -/
def LinearTest (D : ℕ → Finset ℕ) (E : ℕ → ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ (w : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (K : ℕ), negligible b ∧
    ∀ᶠ N : ℕ in atTop, f N = b N + ∑ d ∈ D N, w N d * E N d ∧
      (∑ d ∈ D N, (w N d)^2*|E N d|) ≤ (N:ℝ)*log N ^ K

theorem vertical_linear_transfer {D : ℕ → Finset ℕ} {E : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (dist : negligible (fun N => ∑ d ∈ D N, |E N d|)) (h : LinearTest D E f) :
    negligible f := by
  obtain ⟨w,b,K,bn,plan⟩ := h
  have error : negligible (fun N => ∑ d ∈ D N, w N d * E N d) := by
    intro B c cp
    filter_upwards [dist (K+B*2) (c^2) (by positivity),plan,
      eventually_ge_atTop (2:ℕ)] with N u hv np
    have lp := log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
    let T := ∑ d ∈ D N, |E N d|
    have nn : 0≤T := by unfold T; positivity
    rw [abs_of_nonneg nn] at u
    have cs := Erdos287.Scheme16Small.interpolate (D N) (fun d => |w N d|)
      (fun d => |E N d|) (fun _ => abs_nonneg _)
    simp only [sq_abs] at cs
    have a := abs_sum_le_sum_abs (fun d => w N d * E N d) (D N)
    simp only [abs_mul] at a
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul]
    calc
      _ ≤ (∑ d ∈ D N, |w N d| * |E N d|)^2 * log N ^ (B*2) := by gcongr
      _ ≤ ((N:ℝ)*log N ^ K * T) * log N ^ (B*2) :=
        mul_le_mul_of_nonneg_right (cs.trans (mul_le_mul_of_nonneg_right hv.2 nn)) (by positivity)
      _ = N*(T*log N ^ (K+B*2)) := by rw [pow_add]; ring
      _ ≤ N*(c^2*N) := mul_le_mul_of_nonneg_left u (by positivity)
      _ = (c*N)^2 := by ring
  intro B c cp
  filter_upwards [plan,negligible_add bn error B c cp] with N a hN
  rw [a.1]
  exact hN

def Models (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ θ : ℝ, 0<θ ∧ θ<1 ∧ LinearTest (moduli θ) (verticalError c) f

theorem model_transfer {c : ℝ} {f : ℕ → ℝ} (v : Vertical c) (p : Models c f) :
    negligible f := by
  obtain ⟨θ,h,l,t⟩ := p
  exact vertical_linear_transfer (v θ h l) t

def FourTests (S : ℕ → Finset ℕ) (c : ℝ) (C : ℕ → Cut) (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ f ∈ [typeI, smallProduct, longTail, shells], Models c (rhoTerm S c C L f)

theorem parity_residual_small {S : ℕ → Finset ℕ} {c : ℝ} {C : ℕ → Cut} {L : ℕ → ℕ → ℝ}
    (v : Vertical c) (t : FourTests S c C L) : negligible (rhoGap S c C L) := by
  have h := negligible_add (negligible_add (negligible_add
    (model_transfer v (t typeI (by simp))) (model_transfer v (t smallProduct (by simp))))
    (model_transfer v (t longTail (by simp)))) (model_transfer v (t shells (by simp)))
  rw [funext (rho_gap_exact S c C L)]
  exact h

theorem no_smoothed_gap {g : ℕ → ℝ} (h : negligible g) : ¬SmoothGain g := by
  intro a
  obtain ⟨B,c,cp,win⟩ := smooth_extract a
  obtain ⟨x,hx⟩ := eventually_atTop.mp (h B c cp)
  obtain ⟨X,⟨N,l,_,p⟩,r⟩ := (win.and (eventually_ge_atTop (x+2))).exists
  have lp : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1≤N by omega))
  exact p.not_ge ((mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg lp B)).trans
    (hx N (by omega)))

end
end Erdos287PrimeTheory.Fusion
