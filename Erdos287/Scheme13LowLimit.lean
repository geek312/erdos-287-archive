import Erdos287.Scheme13LowRows
import Erdos287.Scheme13SignedLimit

/-! No dispersion assumption is used on the lower part of either endpoint. -/
namespace Erdos287.Scheme13LowLimit
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open Maynard.Cube Transfer Scheme11Grouped Scheme12Fibers Scheme13Strip Scheme13LowRows
open Scheme13Limits Scheme13Window Scheme13Models Scheme13PairModel Scheme13Mertens
open Scheme13BasicRows Scheme13Remainders Scheme13SignedLimit
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {K W k : ℕ} {b δ : ℝ} {f : V (k+2) → ℝ} {A : Sites (Fin k) → ℕ}

theorem cost_limit (W K : ℕ) (hd : 0 < δ) (hu : δ ≤ 1)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u : Stage => size K (cut δ u.2) (sieve W u) ^ 2 *
      ((x u.2:ℝ)/(log (x u.2))^(16*K+1)) / base K W u) stages (𝓝 0) := by
  apply scaled_err (g:=fun n => (log n)^(16*K) * ((x n:ℝ)/(log (x n))^(16*K+1))) _
    (endpoint_saving _ hc hn hx)
  filter_upwards [big_log,(logTop.comp nTop).eventually_ge_atTop 10,
    nTop.eventually hn] with u hN hl hX
  have h : 0 < u.2 := by exact_mod_cast (lt_trans zero_lt_one hN)
  obtain ⟨a,z⟩ := cut_bounds hd.le hu hN.le
  obtain ⟨pos,bd⟩ := size_bound K (sieve W u) h hl a z
  have lp := log_nonneg (hN.le.trans (Nat.cast_le.mpr hX))
  refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
  exact (pow_le_pow_left₀ pos bd 2).trans_eq (by rw [← pow_mul,show 8*K*2=16*K by omega])

def coeffs (f : V (k+2) → ℝ) (W : ℕ) (δ : ℝ) (u : Stage) :=
  coefficients (cut δ u.2) (sieve W u) (valPair f u)

def cellSide (h : Bool) (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ) (f : V (k+2) → ℝ)
    (x : ℕ → ℕ) (u : Stage) :=
  side h A (coeffs f W δ u) none (some none) (sieve W u) (cut δ u.2)
    (upperCut (sieve W u) u.2 b) (k+2) (x u.2)

def strip (h : Bool) (s : Span) (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ)
    (f : V (k+2) → ℝ) (u : Stage) :=
  band h A (coeffs f W δ u) none (some none) (sieve W u) (cut δ u.2)
    (upperCut (sieve W u) u.2 b) (k+2) (lo s u.2) (hi s u.2)

set_option maxHeartbeats 1500000 in
theorem low_endpoint (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u => cellSide false A W b δ f x u/base (k+2) W u) stages (𝓝 0) := by
  let F (u : Stage) := lower A (coeffs f W δ u) none (some none) (sieve W u)
    (cut δ u.2) (upperCut (sieve W u) u.2 b) (k+2) (x u.2)
  let B (u : Stage) := size (k+2) (cut δ u.2) (sieve W u)
  have htop : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  have data : ∀ᶠ u in stages, 0 < base (k+2) W u ∧ Scheme13Endpoint.Bounded
      (3*Fintype.card (Sites (Fin k))) (B u ^ 2) (F u) := by
    filter_upwards [base_pos (k+2) W,(htop.comp nTop).eventually (eventually_gt_atTop 2),
      (logTop.comp (htop.comp nTop)).eventually_ge_atTop 2] with u hp h2 hl
    have h : 0 ≤ sieveMass (sieve W u) (cut δ u.2) := sum_nonneg fun _ _ => by positivity
    refine ⟨hp,bounded (sys (u.1+1)) (by simp) h2 hl (by unfold B size; positivity) ?_ _ _⟩
    intro d hmem
    have hl' := coefficient_bound (y:=valPair f u) zero_le_one (fun _ _ => t.abs _)
      (mem_filter.mp hmem).1
    simp only [Sites,Fintype.card_option,Fintype.card_fin,one_mul] at hl'
    exact hl'
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Quad (Sites (Fin k)))
  have lim := Scheme13Endpoint.dispersion (a:=16*(k+2)+1) ⟨e,he⟩ data
    (cost_limit W (k+2) hd hu hc hn hx)
  exact lim.congr fun u => by unfold F; rw [identify]; rfl

theorem low_limit (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ) (s : Span) :
    Tendsto (fun u => strip false s A W b δ f u / base (k+2) W u) stages (𝓝 0) := by
  have h := (sys 0).slope none
  have hs := frac_pos s
  have up := low_endpoint sys t hd hu b (by positivity) (upper_big s h) (upper_limit s _)
  have dn := low_endpoint sys t hd hu b (by positivity) (Eventually.of_forall (lower_big s h))
    (lower_limit s _)
  have v := up.sub dn
  rw [sub_zero] at v
  exact v.congr fun u => by rw [← sub_div]; rfl

end
end Erdos287.Scheme13LowLimit
