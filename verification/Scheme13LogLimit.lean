import verification.Scheme13LogRows
import verification.Scheme13DivisorTransform
import verification.Scheme13FixedCut
import Erdos287.Scheme13ContractedBridge

/-! Direct control at each fixed presieve, for each of the two endpoint
cuts. This also permits Cesàro averaging before allowing d to increase. -/
namespace Erdos287.Scheme13LogLimit
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open Maynard.Cube Transfer Scheme11Grouped Scheme12Fibers Scheme13Strip Scheme13LowLimit
open Scheme13Limits Scheme13Window Scheme13Models Scheme13PairModel Scheme13Mertens
open Scheme13BasicRows Scheme13Remainders Scheme13SignedLimit
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {K W k : ℕ} {b δ : ℝ} {f : V (k+2) → ℝ} {A : Sites (Fin k) → ℕ}


open Scheme13FixedCut (slice index log_large log_top base_positive whole_limit toN)
open Scheme13DivisorTransform (unit_bound)

def bound (K W : ℕ) (u : Stage) := (sieveMass (sieve W u) u.2)^K

lemma bound_nn (K W : ℕ) (u : Stage) : 0 ≤ bound K W u :=
  pow_nonneg (sum_nonneg fun _ _ => by positivity) _

theorem cost_limit (d W K : ℕ) {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u : Stage => bound K W u ^ 2 *
      ((x u.2:ℝ)/(log (x u.2))^(K+1)) / base K W u) (slice d) (𝓝 0) := by
  let P := preMod W (d+1)
  have lim := ((((whole_limit d W).pow K).pow 2).mul_const ((residueDensity P)^K*(P:ℝ))).mul
    ((endpoint_saving K hc hn hx).comp (toN d))
  rw [mul_zero] at lim
  refine lim.congr' ?_
  filter_upwards [index d,(log_top d W).eventually (eventually_gt_atTop 0)] with u hi hp
  have eq : sieve W u = P := by simp [P,sieve,hi]
  simp only [Function.comp_apply,base,bound,eq,div_pow]
  have hK := pow_pos hp K
  have rate : (mainLog W u)^K = residueDensity P ^ K * (log u.2)^K := by
    rw [mainLog,eq,scale,mul_pow]
  rw [rate] at hK ⊢
  have hP : 0 < P := eq ▸ sieve_pos W u
  have hr : 0 < residueDensity P := div_pos (by exact_mod_cast Nat.totient_pos.mpr hP)
    (by exact_mod_cast hP)
  have hl : 0 < log u.2 := pos_of_mul_pos_right (show 0 < residueDensity P * log u.2
    by simpa [mainLog,eq,scale] using hp) hr.le
  field_simp

lemma coeff_bound (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1)
    (u : Stage) (h : 1 < (u.2:ℝ)) (W : ℕ) :
    ∀ r ∈ marked (cut δ u.2) (sieve W u) none (some none),
    |coeffs f W δ u r| ≤ bound (k+2) W u := by
  intro r hr
  have hm := unit_bound (y:=valPair f u) (mem_filter.mp hr).1 (cut_bounds hd.le hu h.le).2
    (fun _ _ => t.abs _)
  simpa only [bound,coeffs,Sites,Fintype.card_option,Fintype.card_fin] using hm

def cell (h : Bool) (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ) (f : V (k+2) → ℝ)
    (x : ℕ → ℕ) (u : Stage) :=
  Scheme13LogRows.cell h A (coeffs f W δ u) none (some none) (sieve W u) (cut δ u.2)
    (upperCut (sieve W u) u.2 b) (k+2) (x u.2)

def rest (h : Bool) (s : Span) (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ)
    (f : V (k+2) → ℝ) (u : Stage) :=
  Scheme13LogRows.block h A (coeffs f W δ u) none (some none) (sieve W u) (cut δ u.2)
    (upperCut (sieve W u) u.2 b) (k+2) (lo s u.2) (hi s u.2)

set_option maxHeartbeats 1500000 in
theorem old_endpoint (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u => cellSide false A W b δ f x u/base (k+2) W u) (slice d) (𝓝 0) := by
  let F (u : Stage) := Scheme13LowRows.lower A (coeffs f W δ u) none (some none) (sieve W u)
    (cut δ u.2) (upperCut (sieve W u) u.2 b) (k+2) (x u.2)
  let B := bound (k+2) W
  have htop : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  have data : ∀ᶠ u in slice d, 0 < base (k+2) W u ∧ Scheme13Endpoint.Bounded
      (3*Fintype.card (Sites (Fin k))) (B u ^ 2) (F u) := by
    filter_upwards [base_positive d (k+2) W,(htop.comp (toN d)).eventually (eventually_gt_atTop 2),
      (logTop.comp (htop.comp (toN d))).eventually_ge_atTop 2,log_large d] with u hp h2 hl hN
    refine ⟨hp,Scheme13LowRows.bounded (sys (u.1+1)) (by simp) h2 hl (bound_nn _ _ u)
      (coeff_bound t hd hu u hN W) _ _⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Quad (Sites (Fin k)))
  have lim := Scheme13Endpoint.dispersion (a:=(k+2)+1) ⟨e,he⟩ data
    (cost_limit d W (k+2) hc hn hx)
  exact lim.congr fun u => by unfold F; rw [Scheme13LowRows.identify]; rfl

theorem old_limit (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ) (s : Span) :
    Tendsto (fun u => strip false s A W b δ f u / base (k+2) W u) (slice d) (𝓝 0) := by
  have h := (sys 0).slope none
  have hs := frac_pos s
  have up := old_endpoint d sys t hd hu b (by positivity) (upper_big s h) (upper_limit s _)
  have dn := old_endpoint d sys t hd hu b (by positivity) (Eventually.of_forall (lower_big s h))
    (lower_limit s _)
  have v := up.sub dn
  rw [sub_zero] at v
  exact v.congr fun u => by rw [← sub_div]; rfl


set_option maxHeartbeats 1500000 in
theorem new_endpoint (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun u => cell false A W b δ f x u/base (k+2) W u) (slice d) (𝓝 0) := by
  let F (u : Stage) := Scheme13LogRows.lower A (coeffs f W δ u) none (some none) (sieve W u)
    (cut δ u.2) (upperCut (sieve W u) u.2 b) (k+2) (x u.2)
  let B := bound (k+2) W
  have htop : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  have data : ∀ᶠ u in slice d, 0 < base (k+2) W u ∧ Scheme13LogRows.Controlled
      (3*Fintype.card (Sites (Fin k))) (Fintype.card (Sites (Fin k))+1) (B u ^ 2) (F u) := by
    filter_upwards [base_positive d (k+2) W,(htop.comp (toN d)).eventually (eventually_gt_atTop 2),log_large d] with u hp h2 hN
    refine ⟨hp,Scheme13LogRows.bounded (sys (u.1+1)) (by simp) h2 (bound_nn _ _ u)
      (coeff_bound t hd hu u hN W) _ _⟩
  rw [show Fintype.card (Sites (Fin k))+1 = k+2+1 by
    simp only [Sites,Fintype.card_option,Fintype.card_fin]] at data
  have lim := Scheme13LogRows.dispersion (a:=k+2+1) (Nat.succ_pos _) data
    (cost_limit d W (k+2) hc hn hx)
  exact lim.congr fun u => by unfold F; rw [Scheme13LogRows.identify]; rfl

theorem new_limit (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ) (s : Span) :
    Tendsto (fun u => rest false s A W b δ f u / base (k+2) W u) (slice d) (𝓝 0) := by
  have h := (sys 0).slope none
  have hs := frac_pos s
  have up := new_endpoint d sys t hd hu b (by positivity) (upper_big s h) (upper_limit s _)
  have dn := new_endpoint d sys t hd hu b (by positivity) (Eventually.of_forall (lower_big s h))
    (lower_limit s _)
  have v := up.sub dn
  rw [sub_zero] at v
  exact v.congr fun u => by rw [← sub_div]; rfl


/-- The two high-strip sums differ by a null sequence already at fixed d. -/
theorem difference (d : ℕ) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ) (s : Span) :
    Tendsto (fun u => strip true s A W b δ f u / base (k+2) W u -
      rest true s A W b δ f u / base (k+2) W u) (slice d) (𝓝 0) := by
  have h := (new_limit d sys t hd hu b s).sub (old_limit d sys t hd hu b s)
  rw [sub_zero] at h
  refine h.congr fun u => ?_
  rw [← sub_div,← sub_div]
  have split : rest false s A W b δ f u + rest true s A W b δ f u =
      strip false s A W b δ f u + strip true s A W b δ f u :=
    Scheme13LogRows.block_split _ _ _ _ _ _ _ _ _ _
  exact congrArg (fun v => v / base (k+2) W u) (by linarith only [split])

theorem ordered_difference (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ) (s : Span) :
    Tendsto (fun u => strip true s A W b δ f u / base (k+2) W u -
      rest true s A W b δ f u / base (k+2) W u) stages (𝓝 0) := by
  apply fixed
  intro d
  exact (tendsto_map'_iff.mp (difference d sys t hd hu b s))

theorem stable {α : Type*} {l : Filter α} {u v : α → ℝ}
    (h : Tendsto (fun i => u i - v i) l (𝓝 0)) :
    Tendsto u l (𝓝 0) ↔ Tendsto v l (𝓝 0) := by
  constructor
  · intro t
    have z := t.sub h
    simpa only [sub_zero,sub_sub_cancel] using z
  · intro t
    have z := h.add t
    simpa only [add_zero,sub_add_cancel] using z

theorem high_iff (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (b : ℝ) (s : Span) :
    Scheme13Residual.high s A W b δ f ↔
      Tendsto (fun u => rest true s A W b δ f u / base (k+2) W u) stages (𝓝 0) :=
  stable (ordered_difference sys t hd hu b s)

end
end Erdos287.Scheme13LogLimit
