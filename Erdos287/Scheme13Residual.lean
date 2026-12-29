import Erdos287.Scheme13LowLimit

/-! One signed remainder above the two BV cutoffs. -/
namespace Erdos287.Scheme13Residual
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open Maynard.Cube Transfer Scheme11Grouped Scheme12DoubleBox Scheme12AuxRows
open Scheme13System Scheme13Window Scheme13Limits Scheme13Models Scheme13Moments
open Scheme13Pair Scheme13PairModel Scheme13Remainders Scheme13SignedLimit
open Scheme13LowLimit Scheme13SignedRows Scheme13Strip Scheme13Mertens
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {W k : ℕ} {A : Fin (k+2) → ℕ} {δ b : ℝ} {f : V (k+2) → ℝ}

/-- This contains only the signed discrepancy at the actual moduli
strictly greater than the corresponding endpoint to the power 49/100. -/
def high (s : Span) (A : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ)
    (f : V (k+2) → ℝ) : Prop :=
  Tendsto (fun x => strip true s A W b δ f x / base (k+2) W x) stages (𝓝 0)

set_option maxHeartbeats 1600000 in
theorem majorant (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (s : Span) (e : Sites (Fin k) ≃ Fin (k+2)) :
    ∀ᶠ x in stages, second s W δ A f (e none) (e (some none)) x ≤
      (mainFactor (A (e none)) (sieve W x) (lo s x.2) (hi s x.2) * signedForm W b δ f x +
        strip false s (A ∘ e) W b δ f x + strip true s (A ∘ e) W b δ f x) /
          base (k+2) W x := by
  filter_upwards [big_log,nTop.eventually (ordered s),base_pos (k+2) W] with x hn hx hp
  have hl : x.2 ≤ lo s x.2 := Nat.le_add_right _ _
  obtain ⟨hT,hR⟩ := edge_range hb hd hc hu hn
  let R := upperCut (sieve W x) x.2 b
  have r := system_comp (sys (x.1+1)) e
  have h := majorize r (coeffs f W δ x) none (some none) R (k+2)
    ((hT.trans hR).trans hl) (Nat.succ_le_succ (hR.trans hl)) (hi s x.2)
  rw [split_rows r (by simp) hx] at h
  unfold second
  simp_rw [pair_weight A e t W]
  exact div_le_div_of_nonneg_right h hp.le

set_option maxHeartbeats 1600000 in
theorem pair (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (s : Span) (e : Sites (Fin k) ≃ Fin (k+2)) (dsp : high s (A ∘ e) W b δ f) :
    Upper (second s W δ A f (e none) (e (some none))) (frac s * (2/b*mean (paired f))) := by
  have sy := fun D => system_comp (sys D) e
  obtain ⟨g,lim,hg⟩ := Scheme13SignedLimit.limit hw sy t hd hb hc hu
  have loLim := low_limit sy t hd (by linarith) b s
  have h := (((factor_limit s W ((sys 0).slope (e none))).mul lim).add loLim).add dsp
  rw [add_zero,add_zero] at h
  refine ⟨_,h,?_⟩
  filter_upwards [majorant sys t hd hb hc hu s e,hg,nTop.eventually (ordered s),
    (mainLogTop W).eventually (eventually_gt_atTop 0),base_pos (k+2) W] with x h₁ h₂ hx hl hp
  apply h₁.trans
  rw [add_div,add_div]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have hh := factor_nonneg (a:=A (e none)) (P:=sieve W x) hx
  have h₃ := (div_le_iff₀ (pow_pos hl _)).mp h₂
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hh) hp.le).trans_eq ?_
  unfold factor base
  rw [show k+3=k+2+1 by rfl,pow_succ (mainLog W x) (k+2),div_div_eq_mul_div]
  field_simp

end
end Erdos287.Scheme13Residual
