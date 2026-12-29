import Erdos287.Scheme13PairModel

/-! Simultaneous auxiliary-square bounds at the two actual endpoints. -/
namespace Erdos287.Scheme13Pair
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments Scheme13PairModel
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {k W : ℕ} {δ b : ℝ} {f : V (k+2) → ℝ}

theorem factor_nonneg {a P L U : ℕ} (h : L ≤ U) : 0 ≤ mainFactor a P L U := by
  have hc := Nat.monotone_primeCounting ((Nat.mul_le_mul_left a h).trans (Nat.le_succ _))
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hc)) (by positivity)

def second (s : Span) (W : ℕ) (δ : ℝ) (A : Fin (k+2) → ℕ) (f : V (k+2) → ℝ)
    (i j : Fin (k+2)) (x : Stage) :=
  (∑ n ∈ win s x.2, wgt W δ A f x n * prime (form A i n) * prime (form A j n)) / base (k+2) W x

set_option maxHeartbeats 2000000 in
theorem pair_remainder {A : Fin (k+2) → ℕ} (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2) (s : Span)
    (e : Sites (Fin k) ≃ Fin (k+2)) :
    ∃ c > (0:ℝ), ∀ᶠ x in stages, second s W δ A f (e none) (e (some none)) x ≤
      (mainFactor (A (e none)) (sieve W x) (lo s x.2) (hi s x.2) *
      pairedForm W δ b f x +
        (size (k+2) (cut δ x.2) (sieve W x))^2*c*
        errScale (16*(k+2)+1) (A (e none)) (lo s x.2) (hi s x.2)) / base (k+2) W x := by
  obtain ⟨θ,hθ,gθ⟩ := exists_between hu
  obtain ⟨c,hc,bv⟩ := pair_log_saving (ι:=Sites (Fin k)) gθ (16*(k+2)+1)
  have ha := (sys 0).slope (e none)
  refine ⟨c,hc,?_⟩
  filter_upwards [nTop.eventually (ordered s),base_pos (k+2) W,big_log,
    endpoint_pair s W ha hd hb.le hθ] with x hx hp hn he
  have hL : x.2 ≤ lo s x.2 := Nat.le_add_right _ _
  have ht := (cut_bounds hd.le (by linarith) hn.le).2.trans hL
  obtain ⟨hR,hr⟩ := radius_bounds hb.le (by linarith) hn.le
  have h := bv (valPair f x) (system_comp (sys (x.1+1)) e)
    (show (none : Sites (Fin k)) ≠ some none by simp) ht hR (hr.trans hL) hx
      zero_le_one (fun _ _ => t.abs _) he.1 he.2
  unfold second
  apply div_le_div_of_nonneg_right _ hp.le
  simp_rw [pair_weight A e t W]
  simp only [Sites,Fintype.card_option,Fintype.card_fin,one_mul] at h
  exact h

def Upper (u : Stage → ℝ) (v : ℝ) := ∃ g, Tendsto g stages (𝓝 v) ∧ ∀ᶠ x in stages, u x ≤ g x

set_option maxHeartbeats 1800000 in
theorem pair_upper {A : Fin (k+2) → ℕ} (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2) (s : Span)
    {i j : Fin (k+2)} (ne : i ≠ j) :
    Upper (second s W δ A f i j) (frac s * (2/b*mean (paired f))) := by
  obtain ⟨e,rfl,rfl⟩ := mark ne
  have ha := (sys 0).slope (e none)
  obtain ⟨C,main⟩ := principal_limit hw (fun d => system_comp (sys d) e) t hd
    (by linarith) hb (by linarith)
  obtain ⟨c,hc,cost⟩ := pair_remainder sys t hd hb hu s e
  have lim := ((factor_limit s W ha).mul (bound_limit W k hb (mean (paired f)) C)).add
    (prime_limit hd (by linarith) hc.le (k+2) W s ha)
  rw [add_zero] at lim
  refine ⟨_,lim,?_⟩
  filter_upwards [nTop.eventually (ordered s),base_pos (k+2) W,main,cost,
    (mainLogTop W).eventually (eventually_gt_atTop 0)] with x hx hp hmain hcost hl
  apply hcost.trans
  rw [add_div]
  refine add_le_add ?_ le_rfl
  have hh := factor_nonneg (a:=A (e none)) (P:=sieve W x) hx
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmain hh) hp.le).trans_eq ?_
  unfold factor base
  rw [show k+3=k+2+1 by rfl, pow_succ (mainLog W x) (k+2),div_div_eq_mul_div]
  field_simp


end
end Erdos287.Scheme13Pair
