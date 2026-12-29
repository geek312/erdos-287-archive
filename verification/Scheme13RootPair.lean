import verification.Scheme13RootLimit

/-! A von Mangoldt main term and a one-sided prime-pair moment. No
conversion of individual prime-power discrepancies is needed. -/
namespace Erdos287.Scheme13RootPair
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

open Scheme13RootLimit (ForMarks both)
open Scheme13System Scheme13Pair Scheme13SignedRows Scheme12DoubleBox

def scaleFactor (s : Span) (W a : ℕ) (x : Stage) :=
  Scheme13MangoldtRows.factor a (sieve W x) (lo s x.2) (hi s x.2) *
    sieve W x * mainLog W x / x.2 / log x.2

theorem scale_limit (s : Span) (W : ℕ) {a : ℕ} (ha : 0 < a) :
    Tendsto (scaleFactor s W a) stages (𝓝 (frac s)) := by
  have t := (((upper_limit s a).sub (lower_limit s a)).div_const (a:ℝ)).comp nTop
  rw [show ((a:ℝ)*(1+frac s)-a)/a = frac s by field_simp; ring] at t
  refine t.congr' ?_
  filter_upwards [big_log] with x hx
  have pos := sieve_pos W x
  have nz := Nat.totient_pos.mpr pos
  have hl := log_pos hx
  have h : 0 < (x.2:ℝ) := zero_lt_one.trans hx
  simp only [Function.comp_apply,scaleFactor,Scheme13MangoldtRows.factor,mainLog,
    scale,residueDensity,← sub_div]
  field_simp

variable {F : Fin (k+2) → ℕ}

theorem upper (sys : ∀ D, System F (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (s : Span) (e : Sites (Fin k) ≃ Fin (k+2)) :
    ∀ᶠ x in stages, second s W δ F f (e none) (e (some none)) x ≤
      scaleFactor s W (F (e none)) x * (signedForm W b δ f x / mainLog W x^(k+3)) +
      Scheme13RootLimit.error (F ∘ e) W b δ f s x / base (k+2) W x / log x.2 := by
  filter_upwards [big_log,nTop.eventually (ordered s),base_pos (k+2) W,
    (mainLogTop W).eventually (eventually_gt_atTop 0)] with x hn hx hp hz
  have hl : x.2 ≤ lo s x.2 := Nat.le_add_right _ _
  obtain ⟨hT,hR⟩ := edge_range hb hd hc hu hn
  let R := upperCut (sieve W x) x.2 b
  have r := system_comp (sys (x.1+1)) e
  have h := Scheme13MangoldtRows.majorant r (coeffs f W δ x) none (some none) (hi s x.2) R (k+2)
    ((hT.trans hR).trans hl) (Nat.succ_le_succ (hR.trans hl)) hl hn
  rw [exact_sum r (by simp) hx] at h
  unfold second
  simp_rw [pair_weight F e t W]
  refine (div_le_div_of_nonneg_right ((le_div_iff₀ (log_pos hn)).mpr h) hp.le).trans_eq ?_
  rw [div_right_comm,add_div,add_div]
  apply congrArg₂ (·+·) _ rfl
  change (Scheme13MangoldtRows.factor (F (e none)) (sieve W x) (lo s x.2) (hi s x.2) *
    signedForm W b δ f x / base (k+2) W x) / log x.2 = _
  have hl' := log_pos hn
  have pos := sieve_pos W x
  have hn' : 0 < (x.2:ℝ) := zero_lt_one.trans hn
  unfold scaleFactor base
  rw [show k+3=k+2+1 by rfl,pow_succ (mainLog W x) (k+2)]
  field_simp

theorem scale_nonneg {a : ℕ} {s : Span} {x : Stage} (hx : lo s x.2 ≤ hi s x.2)
    (hn : 1 < (x.2:ℝ)) (hl : 0 < mainLog W x) : 0 ≤ scaleFactor s W a x := by
  have t := (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  have b : 0 ≤ ((a*hi s x.2+1:ℕ):ℝ) - (a*lo s x.2:ℕ) := sub_nonneg.mpr (by exact_mod_cast t)
  have l := log_pos hn
  unfold scaleFactor Scheme13MangoldtRows.factor
  positivity

theorem pair (hw : 0 < W) (sys : ∀ D, System F (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3)
    (hβ : b < β) (hu : β ≤ 1) (hj : b ≤ (β-b)*J) (ha : 2*δ ≤ α)
    (s : Span) (e : Sites (Fin k) ≃ Fin (k+2)) (dsp : ForMarks (F ∘ e) W β α J) :
    Upper (second s W δ F f (e none) (e (some none))) (frac s * (2/b*mean (paired f))) := by
  have sy := fun D => system_comp (sys D) e
  have ub := hβ.le.trans hu
  obtain ⟨g,lim,hg⟩ := Scheme13SignedLimit.limit hw sy t hd hb hc ub
  have h := (both sy t hd (by linarith) hb hβ hu hj ha dsp s).div_atTop (logTop.comp nTop)
  have z := ((scale_limit s W ((sys 0).slope (e none))).mul lim).add h
  rw [add_zero] at z
  refine ⟨_,z,?_⟩
  filter_upwards [upper sys t hd hb hc ub s e,hg,nTop.eventually (ordered s),big_log,
    (mainLogTop W).eventually (eventually_gt_atTop 0)] with x h₁ h₂ hx hn hl
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (scale_nonneg hx hn hl)) le_rfl)

end
end Erdos287.Scheme13RootPair
