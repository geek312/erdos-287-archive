import verification.Scheme13RootSum
import verification.Scheme13LogLimit

/-! Use the endpoint estimate at each fixed presieve. Constants and
thresholds are allowed to depend on the fixed slopes and presieve. -/
namespace Erdos287.Scheme13RootLimit
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open Maynard.Cube Transfer Scheme11Grouped Scheme12Fibers Scheme13Strip Scheme13LowLimit
open Scheme13Limits Scheme13Window Scheme13Models Scheme13PairModel Scheme13Mertens
open Scheme13BasicRows Scheme13Remainders Scheme13SignedLimit Scheme13GroupLabels Scheme13RootSum
open Scheme12AuxModel (Sites)
open Scheme13FixedCut (slice index log_large log_top base_positive whole_limit toN)
open Scheme13LogLimit (bound coeff_bound)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
variable {K W k J : ℕ} {b β α δ : ℝ} {f : V (k+2) → ℝ} {A : Sites (Fin k) → ℕ}

def endpoint (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ) (f : V (k+2) → ℝ)
    (x : ℕ → ℕ) (u : Stage) :=
  bill A none (some none) (sieve W u) (cut δ u.2) (coeffs f W δ u)
    (upperCut (sieve W u) u.2 b) (k+2) (x u.2)

def error (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ) (f : V (k+2) → ℝ)
    (s : Span) (u : Stage) :=
  endpoint A W b δ f (fun N => A none * hi s N + 1) u -
    endpoint A W b δ f (fun N => A none * lo s N) u

def Saving (K J : ℕ) := K+1+(3*J+4)

def ForMarks (A : Sites (Fin k) → ℕ) (W : ℕ) (β α : ℝ) (J : ℕ) :=
  ∀ D, RootEstimate A none (some none) (preMod W (D+1)) β α (Saving (k+2) J)

theorem one_endpoint (d : ℕ) (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1)
    (hb : 0 < b) (hβ : b < β) (hβ' : β ≤ 1) (hj : b ≤ (β-b)*J)
    (ha : 2*δ ≤ α) (dsp : ForMarks A W β α J)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u => endpoint A W b δ f x u / base (k+2) W u) (slice d) (𝓝 0) := by
  have htop : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  have z := htop.comp (toN d)
  have cost := (Scheme13LogLimit.cost_limit d W (k+2) hc hn hx).const_mul (10^(3*J+4) : ℝ)
  rw [mul_zero] at cost
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ cost
  filter_upwards [base_positive d (k+2) W,z.eventually_ge_atTop 2,
    (logTop.comp z).eventually_ge_atTop 1,log_large d,(toN d).eventually hn,index d,
    ((level_top hb).comp (toN d)).eventually_ge_atTop 2,z.eventually (dsp d)]
    with u hp h2 hl hN hn' eq ht he
  have h : RootBound A none (some none) (sieve W u) β α (Saving (k+2) J) (x u.2) := by
    simpa only [sieve,eq,Function.comp_apply] using he
  have v := estimate (J:=J) (K:=k+2) h hN.le hn' (by exact_mod_cast h2) hl hb hβ hβ'
    hj hd ha ht (coeff_bound t hd hu u hN W)
  rw [Function.comp_apply,abs_div,abs_of_pos hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right v hp.le

theorem both (sys : ∀ D, System A (preMod W D)) (t : Test f δ)
    (hd : 0 < δ) (hu : δ ≤ 1) (hb : 0 < b) (hβ : b < β) (hβ' : β ≤ 1)
    (hj : b ≤ (β-b)*J) (ha : 2*δ ≤ α) (dsp : ForMarks A W β α J) (s : Span) :
    Tendsto (fun u => error A W b δ f s u / base (k+2) W u) stages (𝓝 0) := by
  apply fixed
  intro d
  have h := (sys 0).slope none
  have hs := frac_pos s
  have up := one_endpoint d t hd hu hb hβ hβ' hj ha dsp (by positivity)
    (upper_big s h) (upper_limit s _)
  have dn := one_endpoint d t hd hu hb hβ hβ' hj ha dsp (by positivity)
    (Eventually.of_forall (lower_big s h)) (lower_limit s _)
  have v := up.sub dn
  rw [sub_zero] at v
  exact tendsto_map'_iff.mp (v.congr fun u => by rw [← sub_div]; rfl :
    Tendsto (fun u => error A W b δ f s u / base (k+2) W u) (slice d) (𝓝 0))

end
end Erdos287.Scheme13RootLimit
