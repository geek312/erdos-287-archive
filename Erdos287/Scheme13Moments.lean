import Erdos287.Scheme13Models

/-! Convergence of the first two arithmetic quantities, even when the second
marked prime will later be treated with a different sieve. -/
namespace Erdos287.Scheme13Moments
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models
open scoped Classical
noncomputable section

variable {K W : ℕ} {δ : ℝ} {A : Fin K → ℕ} {f : V K → ℝ} {a : ℕ}

def factor (s : Span) (W a : ℕ) (x : Stage) :=
  mainFactor a (sieve W x) (lo s x.2) (hi s x.2) * sieve W x * mainLog W x / x.2

theorem factor_limit (s : Span) (W : ℕ) (ha : 0 < a) :
    Tendsto (factor s W a) stages (𝓝 (frac s)) := by
  apply fixed
  intro d
  simp only [factor,mainLog,sieve]
  exact main_limit s ha (show 0 < preMod W (d+1) from sieve_pos W (d,0))

theorem mass_convergence (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : 2*δ < 1) (s : Span) :
    Tendsto (fun x => (∑ n ∈ win s x.2, wgt W δ A f x n) / base K W x)
      stages (𝓝 (frac s * mean (squareTest f))) := by
  refine near_limit (((span_limit s).comp nTop).mul
    (ordinary_limit hw sys t hd (by linarith))) (mass_limit hd hu K W) ?_
  filter_upwards [nTop.eventually (ordered s),base_pos K W] with x hx hp
  let T := cut δ x.2
  let P := sieve W x
  let l := coefficients T P (valAt f x)
  have m := mass_error (sys (x.1+1)) l T hx
  have q : (∑ d ∈ support T P, |l d|) ≤
      (T:ℝ) * (harmonic T:ℝ)^K * size K T P := by
    simpa only [Fintype.card_fin,one_mul,size] using
      coefficient_total (T:=T) (P:=P) (y:=valAt f x) zero_le_one (fun _ _ => t.abs _)
  have h := m.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) q 2)
  have he : spanLen (lo s x.2) (hi s x.2)/x.2 *
      (alg W δ f ordinaryKernel x/(mainLog W x)^K) =
      spanLen (lo s x.2) (hi s x.2)/P * alg W δ f ordinaryKernel x/base K W x := by
    have pos := sieve_pos W x
    unfold base P
    field_simp
  simp only [Function.comp_apply]
  rw [he,← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

theorem endpoint_pair (s : Span) (W : ℕ) (ha : 0 < a)
    {θ b : ℝ} (hd : 0 < δ) (hb : 0 ≤ b) (hlt : b+2*δ < θ) :
    ∀ᶠ x in stages,
      Endpoint θ a (sieve W x) (cut δ x.2) (radius b x.2) (a*hi s x.2+1) ∧
      Endpoint θ a (sieve W x) (cut δ x.2) (radius b x.2) (a*lo s x.2) :=
  at_fixed fun d => (endpoints hd hb hlt a (preMod W (d+1)) (upper_big s ha)).and
    (endpoints hd hb hlt a (preMod W (d+1)) (Eventually.of_forall (lower_big s ha)))

theorem single_convergence (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : 2*δ < 1/2) (s : Span) (i : Fin K) :
    Tendsto (fun x => (∑ n ∈ win s x.2, wgt W δ A f x n * prime (form A i n)) / base K W x)
      stages (𝓝 (frac s * mean (fun z => f z * integrate i f z))) := by
  obtain ⟨θ,hθ,gθ⟩ := exists_between hu
  obtain ⟨c,hc,bv⟩ := single_log_saving (ι:=Fin K) gθ (16*K+1)
  have ha := (sys 0).slope i
  have hh : δ ≤ 1 := by linarith
  refine near_limit ((factor_limit s W ha).mul (marked_limit hw sys t hd hh i))
     (prime_limit hd hh hc.le K W s ha) ?_
  have ep := endpoint_pair s W ha hd (le_refl (0:ℝ)) (show 0+2*δ < θ by linarith)
  simp only [radius,zero_div,rpow_zero] at ep
  filter_upwards [nTop.eventually (ordered s),base_pos K W,big_log,ep,
    (mainLogTop W).eventually (eventually_gt_atTop 0)] with x hx hp hn he hl
  have ht := (cut_bounds hd.le hh hn.le).2.trans (Nat.le_add_right x.2 s.shift)
  have h := bv (valAt f x) (sys (x.1+1)) ht hx (fun _ _ => t.abs _) he.1 he.2
  rw [Fintype.card_fin] at h
  have eq : factor s W (A i) x * (alg W δ f (primeKernel i) x/(mainLog W x)^(K+1)) =
      mainFactor (A i) (sieve W x) (lo s x.2) (hi s x.2) *
      alg W δ f (primeKernel i) x/base K W x := by
    have := sieve_pos W x
    unfold factor base
    rw [pow_succ]
    field_simp
  rw [eq,← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

end
end Erdos287.Scheme13Moments
