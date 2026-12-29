import Erdos287.Scheme13SignedBound
import Erdos287.Scheme13Pair

/-! Exact cancellation of the upper-sieve constant and the conditioned
Mertens product, followed by the remaining two-coordinate integral. -/
namespace Erdos287.Scheme13SignedLimit
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open PrimeConditioned Ordinary Maynard.Cube Transfer Scheme10Far Scheme11Grouped Scheme11Projection
open Scheme12SignedModel Scheme12DoubleBox Scheme13System Scheme13SignedRows Scheme13SignedPrincipal
open Scheme13Limits Scheme13Window Scheme13Models Scheme13Pair Scheme13PairModel Scheme13Mertens
open Scheme13Correction Scheme13SignedBound
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {W k : ℕ} {A : Sites (Fin k) → ℕ} {b δ : ℝ} {f : V (k+2) → ℝ}

/-- The maximum only supplies a total definition at the initial indices. -/
def upperCut (P N : ℕ) (b : ℝ) : RosserCut where
  P := goodPrimes P (edge b N)
  prime _ h := (mem_filter.mp h).2.1
  z := edge b N + 1
  D := max 2 (level b N)
  level := lt_of_lt_of_le one_lt_two (le_max_left _ _)

theorem upperCut_level {P N : ℕ} (h : 2 ≤ level b N) : (upperCut P N b).D = level b N :=
  max_eq_right h

def signedForm (W : ℕ) (b δ : ℝ) (f : V (k+2) → ℝ) (x : Stage) :=
  formSum (coefficients (cut δ x.2) (sieve W x) (valPair f x)) none (some none)
    (sieve W x) (cut δ x.2) (upperCut (sieve W x) x.2 b) (k+2)

def gram (W k : ℕ) (m C : ℝ) (x : Stage) :=
  m + abelError (k+4) (sieve W x) x.2 C +
    2*(3*((k:ℝ)+1)^2)/x.1*(sieveMass (sieve W x) x.2/mainLog W x)^(k+4)

theorem gram_limit (W k : ℕ) (m C : ℝ) :
    Tendsto (gram W k m C) stages (𝓝 m) := by
  have h := ((tendsto_const_nhds (x:=m)).add (abel_limit W (k+4) C)).add
      ((coeff_small (2*(3*((k:ℝ)+1)^2))).mul ((ratio_limit W).pow (k+4)))
  rw [zero_mul,add_zero,add_zero] at h
  exact h

def leading := 2 * exp eulerMascheroniConstant / 3

theorem edge_range (_hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3)
    (hu : b ≤ 1) {N : ℕ} (hn : 1 < (N:ℝ)) : cut δ N ≤ edge b N ∧ edge b N ≤ N := by
  rw [edge_eq]
  exact ⟨Nat.floor_mono (rpow_le_rpow_of_exponent_le hn.le hc),
    (cut_bounds (le_trans hd.le hc) (by linarith) hn.le).2⟩

theorem normalize (k : ℕ) (L m G r c : ℝ) (hl : 0 < L) :
    r*(L^(k+4)*m + c*G^(k+4)) =
      L^(k+3) * (r*L*(m+c*(G/L)^(k+4))) := by
  rw [div_pow]
  field_simp
  ring

set_option maxHeartbeats 2200000 in
theorem signed_upper (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) :
    ∃ C, ∀ ε > (0:ℝ), ∀ᶠ x in stages, signedForm W b δ f x ≤
      mainLog W x ^ (k+3) * ((leading + ε) *
        (normalized k W b x * gram W k (mean (paired f)) C x)) := by
  obtain ⟨C,_,box⟩ := diagonal_to_C t.smooth (fun z => (t.bounds z).1)
  refine ⟨C,fun ε he => ?_⟩
  have top := (level_top hb).comp nTop
  filter_upwards [top.eventually (signed_model_bound (ι:=Fin k) he),top.eventually_ge_atTop 2,
    big_log,(mainLogTop W).eventually (eventually_gt_atTop 0),dTop.eventually_ge_atTop (k+2),
    large_d (3*((k:ℝ)+1)^2)] with x hs hv hn hl ha hz
  let P := sieve W x
  let X := edge b x.2
  let L := mainLog W x
  let G := sieveMass P x.2
  let R := upperCut P x.2 b
  let y := valPair f x
  obtain ⟨ht,hX⟩ := edge_range hb hd hc hu hn
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) X
  let M := marks r inj
  let z := eraseTwo X P (Scheme12Centered.pad (cut δ x.2) P y)
  have hp (p : PrimeIndex X P) : k + 2 < p.val :=
    lt_trans (Nat.lt_succ_of_le ha) (beyond hw.ne' p)
  have hp' (p : PrimeIndex X P) : 4 ≤ p.val := by have := beyond hw.ne' p; omega
  have eq : signedForm W b δ f x = modelMean (Scheme12Mixture.oneSet M) (fun a =>
      Z (dropRoot (dropRoot r)) z a ^ 2 *
      Chen.LinearSieve.rosserEval (unblocked M a) Chen.LinearSieve.primeDensity
        (X+1) true (level b x.2)) := by
    have m := exact_model A r law inj ht (R:=R) rfl (by intro p; rw [Fintype.card_fin]; exact hp p) y
    rw [Fintype.card_fin,show R.D=level b x.2 from upperCut_level hv] at m
    exact m
  have hmx := mixed_upper (T:=cut δ x.2) hw.ne' (by omega : 2 ≤ x.1)
    hX M (dropped_injective r inj) y (fun _ => t.bounds _) (by simpa using hz)
  simp only [Fintype.card_fin] at hmx
  have main := box (sieve_pos W x) hn
  rw [Nat.floor_natCast] at main
  have hdiag : diagonal (eraseTwo x.2 P y) x.2 P ≤
      L^(k+4)*(mean (paired f)+abelError (k+4) P x.2 C) :=
    ((div_le_iff₀ (pow_pos hl _)).mp main).trans_eq (mul_comm _ _)
  rw [eq]
  refine (hs M hp' z).trans ?_
  have hvp := Scheme12Conditioning.V_pos M hp'
  have h1 := mul_le_mul_of_nonneg_left
    (hmx.trans (add_le_add hdiag le_rfl)) hvp.le
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * exp eulerMascheroniConstant / 3 + ε)).trans_eq ?_
  rw [volume M (dropped_injective r inj),Fintype.card_fin]
  change (leading + ε) * (Scheme13Correction.factor k X P *
    (L^(k+4) * (mean (paired f)+abelError (k+4) P x.2 C) +
    2*(3*((k:ℝ)+1)^2)/x.1 * G^(k+4))) = _
  rw [normalize k _ _ _ _ _ (show 0<L from hl), mul_left_comm]
  rfl


theorem approach {u : Stage → ℝ} {v : ℝ} (h : ∀ a > v, ∀ᶠ x in stages, u x < a) :
    Upper u v := by
  refine ⟨fun x => max (u x) v,tendsto_order.mpr ⟨?_,?_⟩,
    Eventually.of_forall fun x => le_max_left _ _⟩
  · exact fun a ha => Eventually.of_forall fun x => ha.trans_le (le_max_right _ _)
  · exact fun a ha => (h a ha).mono fun x hx => max_lt hx ha

theorem leading_cancel (b m : ℝ) :
    leading * (exp (-eulerMascheroniConstant)/(b/3)*m) = 2/b*m := by
  rw [leading,exp_neg]
  have h := exp_pos eulerMascheroniConstant
  by_cases he : b = 0
  · simp [he]
  field_simp

theorem limit (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) :
    Upper (fun x => signedForm W b δ f x / mainLog W x ^ (k+3))
      (2/b*mean (paired f)) := by
  obtain ⟨C,h⟩ := signed_upper hw sys t hd hb hc hu
  let m := mean (paired f)
  let a := exp (-eulerMascheroniConstant)/(b/3)*m
  apply approach
  intro v hv
  have ha : leading * a < v := (leading_cancel b m).trans_lt hv
  have small : Tendsto (fun ε : ℝ => (leading+ε)*a) (𝓝[>] 0) (𝓝 (leading * a)) := by
    simpa only [add_zero,id_eq] using
      ((tendsto_const_nhds (x:=leading)).add (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).mul_const a
  obtain ⟨ε,he,hv'⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (small.eventually (gt_mem_nhds ha))).exists
  have lim := ((product_limit hw k hb).mul (gram_limit W k m C)).const_mul (leading+ε)
  filter_upwards [h ε he,lim.eventually (gt_mem_nhds hv'),
    (mainLogTop W).eventually (eventually_gt_atTop 0)] with x hx ht hl
  exact lt_of_le_of_lt ((div_le_iff₀ (pow_pos hl _)).mpr (hx.trans_eq (mul_comm _ _))) ht


end
end Erdos287.Scheme13SignedLimit
