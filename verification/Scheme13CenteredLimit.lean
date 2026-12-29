import verification.Scheme13CenteredRows

/-! The change of center costs a small-modulus error, uniformly over
the retained subsets of Rosser divisors. The presieve stays fixed. -/
namespace Erdos287.Scheme13CenteredLimit
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open Maynard.Cube Transfer Scheme11Grouped Scheme12Fibers Scheme13Strip Scheme13LowLimit
open Scheme13Limits Scheme13Window Scheme13Models Scheme13PairModel Scheme13Mertens
open Scheme13BasicRows Scheme13Remainders Scheme13SignedLimit
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {K W k : ℕ} {b δ : ℝ} {f : V (k+2) → ℝ} {A : Sites (Fin k) → ℕ}


open Scheme13FixedCut (slice index log_large log_top base_positive whole_limit toN)

open Scheme13LogLimit (bound bound_nn coeff_bound rest)
open Scheme13CenteredRows (batch endpoint decomposition)

theorem small_cut (C : ℕ) (B : ℝ) (hd : 0 < δ) (hδ : 2*δ < 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, N ≤ x →
      C*(cut δ N)^2 ≤ Scheme13LogBV.cut B x := by
  let θ := (2*δ + 1/2)/2
  have hθ : θ < 1/2 := by unfold θ; linarith
  have ht : 0 < θ - 2*δ := by unfold θ; linarith
  have hp : 0 ≤ θ := by linarith
  have top : Tendsto (fun N : ℕ => (N:ℝ)^(θ-2*δ)) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨z,hz⟩ := eventually_atTop.mp (Scheme13LogBV.contains_power B hθ)
  filter_upwards [eventually_ge_atTop z,top.eventually_ge_atTop (C:ℝ),
    eventually_gt_atTop 0] with N hN h hn x hx
  have np : (0:ℝ) < N := by exact_mod_cast hn
  have le : (↑(cut δ N):ℝ) ≤ (N:ℝ)^δ := Nat.floor_le (Real.rpow_nonneg np.le _)
  refine le_trans (Nat.le_floor ?_) (hz x (hN.trans hx))
  push_cast
  calc
    _ ≤ (N:ℝ)^(θ-2*δ) * ((N:ℝ)^δ)^2 := by gcongr
    _ = (N:ℝ)^θ := by
      rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
      push_cast; ring_nf
    _ ≤ _ := Real.rpow_le_rpow np.le (by exact_mod_cast hx) hp

theorem cutoff_bound {x N : ℕ} (P : ℕ) (hx : 2 < x) (hn : 1 ≤ N) (hnx : N ≤ x)
    (hu : b ≤ 1) : ⌊(upperCut P N b).D⌋₊ ≤ x := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  apply Nat.floor_le_of_le
  change max 2 ((N:ℝ)^b) ≤ x
  exact max_le (by exact_mod_cast hx.le) ((rpow_le_rpow_of_exponent_le hn' hu).trans
    (by rw [rpow_one]; exact_mod_cast hnx))

theorem cost (d W K : ℕ) {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u : Stage => Scheme13CenteredRows.scale (bound K W u) (x u.2) *
      ((x u.2:ℝ)/(log (x u.2))^(K+3)) / base K W u) (slice d) (𝓝 0) := by
  have z := (Scheme13LogLimit.cost_limit d W K hc hn hx).const_mul 4
  rw [mul_zero] at z
  have ht : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  refine z.congr' ?_
  filter_upwards [(ht.comp (toN d)).eventually (eventually_gt_atTop 2)] with u h
  have lp : 0 < log (x u.2) := zero_lt_one.trans_le (Scheme13LogBV.log_one h)
  rw [Scheme13CenteredRows.scale,show K+3 = (K+1)+2 by omega,pow_add _ (K+1)]
  field_simp

def primeSide (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ) (f : V (k+2) → ℝ)
    (x : ℕ → ℕ) (u : Stage) :=
  endpoint A (coeffs f W δ u) none (some none) (sieve W u) (cut δ u.2)
    (upperCut (sieve W u) u.2 b) (k+2) (x u.2)

def residual (s : Span) (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ)
    (f : V (k+2) → ℝ) (u : Stage) :=
  primeSide A W b δ f (fun n => A none * hi s n + 1) u -
    primeSide A W b δ f (fun n => A none * lo s n) u

set_option maxHeartbeats 1500000 in
theorem correction_limit (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hδ : 2*δ < 1/2) (_hb : 0 < b) (hu : b ≤ 1)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u => (Scheme13LogLimit.cell true A W b δ f x u - primeSide A W b δ f x u) /
      base (k+2) W u) (slice d) (𝓝 0) := by
  let F (u : Stage) := batch A (coeffs f W δ u) none (some none) (sieve W u)
    (cut δ u.2) (upperCut (sieve W u) u.2 b) (k+2) (x u.2)
  let B := bound (k+2) W
  let r := 3*Fintype.card (Sites (Fin k))
  let C := A none * preMod W (d+1)
  have htop : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  have data : ∀ᶠ u in slice d, 0 < base (k+2) W u ∧ Scheme13LogRows.Controlled
      r (k+2+3) (Scheme13CenteredRows.scale (B u) (x u.2)) (F u) := by
    filter_upwards [base_positive d (k+2) W,(htop.comp (toN d)).eventually (eventually_gt_atTop 2),
      log_large d, index d,(toN d).eventually hn,
      (toN d).eventually (small_cut C (Scheme13LogBV.exponent r (k+2+3)) hd hδ)]
      with u hp h2 hN hu' ge sub
    have one : 1 ≤ u.2 := by exact_mod_cast hN.le
    refine ⟨hp,Scheme13CenteredRows.bounded (sys (u.1+1)) (by simp) h2 (bound_nn _ _ u)
      (coeff_bound t hd (by linarith) u hN W) _ _ (cutoff_bound _ h2 one ge hu) ?_⟩
    simpa only [C,r,sieve,hu',Function.comp_apply] using sub (x u.2) ge
  have lim := Scheme13LogRows.dispersion (a:=k+2+3) (Nat.succ_pos _) data
    (cost d W (k+2) hc hn hx)
  refine lim.congr fun u => ?_
  unfold F Scheme13LogLimit.cell primeSide
  have sy : System A (sieve W u) := sys (u.1+1)
  rw [decomposition sy (show (none : Sites (Fin k)) ≠ some none by simp)]

theorem difference (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hδ : 2*δ < 1/2) (hb : 0 < b) (hu : b ≤ 1)
    (s : Span) :
    Tendsto (fun u => rest true s A W b δ f u / base (k+2) W u -
      residual s A W b δ f u / base (k+2) W u) (slice d) (𝓝 0) := by
  have h := (sys 0).slope none
  have hs := frac_pos s
  have up := correction_limit d sys t hd hδ hb hu (by positivity) (upper_big s h) (upper_limit s _)
  have dn := correction_limit d sys t hd hδ hb hu (by positivity) (Eventually.of_forall (lower_big s h))
    (lower_limit s _)
  have v := up.sub dn
  rw [sub_zero] at v
  refine v.congr fun u => ?_
  rw [← sub_div, ← sub_div]
  unfold residual rest Scheme13LogRows.block Scheme13LogLimit.cell
  congr 1
  ring

end
end Erdos287.Scheme13CenteredLimit
