import Mathlib

/-! Numerical margin after a short-row reciprocal loss and a further O(1/log M)
loss. The bounds for those losses are hypotheses. -/
namespace Erdos287.Scheme12CompletionMargin
open Filter Real
open scoped Topology
noncomputable section

def x (M : ℕ) : ℝ := log M
def y (M : ℕ) : ℝ := log (x M)
def z (M : ℕ) : ℝ := log (y M)
def w (M : ℕ) : ℝ := log (z M)
def cutoff (M : ℕ) : ℝ := 32*x M*y M*z M^4

theorem endpoint_log {M a t : ℝ} (hm : 0 < M) (ha : 0 < a)
    (bound : a ≤ exp (-1)*M*(1-t)) : 1+t ≤ log (M/a) := by
  have h : exp 1*a/M ≤ 1-t := by
    apply (div_le_iff₀ hm).mpr
    have h₁ := mul_le_mul_of_nonneg_left bound (exp_pos 1).le
    rw [← mul_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at h₁
    exact h₁.trans_eq (mul_comm _ _)
  have l := log_le_sub_one_of_pos (div_pos (mul_pos (exp_pos 1) ha) hm)
  rw [log_div (by positivity) hm.ne',log_mul (exp_pos _).ne' ha.ne',log_exp] at l
  rw [log_div hm.ne' ha.ne']
  linarith only [h,l]

theorem finite_margin {X Y Z W C L : ℝ} (hx : 0 < X) (hy : 1 ≤ Y)
    (hz : Z ≤ Y) (hw : W ≤ Z) (hc : 0 < C) (gap : 2*C+3 ≤ W)
    (scale : 49*Y^2 ≤ X) (hl : 1+(Y+Z+5*W)/X ≤ L) :
    2/X ≤ (W-2*C-1)/X ∧
    (W-2*C-1)/X ≤ L*(1-(Y+Z+4*W+C)/X)-1-C/X := by
  let A := Y+Z+5*W
  let B := Y+Z+4*W+C
  have apos : 0 ≤ A := by dsimp only [A]; linarith
  have bpos : 0 ≤ B := by dsimp only [B]; linarith
  have a : A ≤ 7*Y := by dsimp only [A]; linarith
  have b : B ≤ 7*Y := by dsimp only [B]; linarith
  have bx : B ≤ X := by nlinarith only [b,hy,scale]
  have prod : A*B ≤ X :=
    (mul_le_mul a b bpos (apos.trans a)).trans
      (by linarith only [scale])
  have pos : 0 ≤ 1-B/X := sub_nonneg.mpr ((div_le_one hx).mpr bx)
  refine ⟨div_le_div_of_nonneg_right (by linarith) hx.le,?_⟩
  change _ ≤ L*(1-B/X)-1-C/X
  apply le_trans _ (sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_right hl pos) 1) (C/X))
  change _ ≤ (1+A/X)*(1-B/X)-1-C/X
  have diff : A-B = W-C := by dsimp only [A,B]; ring
  field_simp
  linarith only [prod,congrArg (fun u => u*X) diff]

theorem large_scales (C : ℝ) : ∀ᶠ M : ℕ in atTop,
    0 < x M ∧ 1 ≤ y M ∧ 1 ≤ z M ∧ 2*C+3 ≤ w M ∧ 49*y M^2 ≤ x M := by
  have tx : Tendsto x atTop atTop := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ty : Tendsto y atTop atTop := tendsto_log_atTop.comp tx
  have tz : Tendsto z atTop atTop := tendsto_log_atTop.comp ty
  have tw : Tendsto w atTop atTop := tendsto_log_atTop.comp tz
  have tq : Tendsto (fun M => y M^2/x M) atTop (𝓝 0) := by
    simpa [Function.comp_def,y] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tx
  filter_upwards [tx.eventually_gt_atTop 0,ty.eventually_ge_atTop 1,tz.eventually_ge_atTop 1,
    tw.eventually_ge_atTop (2*C+3),tq.eventually_lt_const (by norm_num : (0:ℝ)<1/49)]
    with M hx hy hz hw hq
  exact ⟨hx,hy,hz,hw,by linarith only [(div_lt_iff₀ hx).mp hq]⟩

theorem eventual_margin {C : ℝ} (hc : 0 < C) :
    ∀ᶠ M : ℕ in atTop, ∀ L : ℝ, 1+(y M+z M+5*w M)/x M ≤ L →
      2/x M ≤ L*(1-(y M+z M+4*w M+C)/x M)-1-C/x M := by
  filter_upwards [large_scales C] with M h
  obtain ⟨hx,hy,hz,hw,hs⟩ := h
  have zy : z M ≤ y M := (log_le_sub_one_of_pos (zero_lt_one.trans_le hy)).trans
    (sub_le_self _ zero_le_one)
  have wz : w M ≤ z M := (log_le_sub_one_of_pos (zero_lt_one.trans_le hz)).trans
    (sub_le_self _ zero_le_one)
  intro L hl
  obtain ⟨a,b⟩ := finite_margin hx hy zy wz hc hw hs hl
  exact a.trans b

theorem log_cutoff {M : ℕ} (hx : 0 < x M) (hy : 0 < y M) (hz : 0 < z M) :
    log (cutoff M) = y M + z M + 4*w M + log 32 := by
  rw [cutoff,log_mul (by positivity) (by positivity),log_mul (by positivity) hy.ne',
    log_mul (by norm_num) hx.ne',log_pow]
  change log 32 + y M + z M + ((4:ℕ):ℝ)*w M = _
  push_cast
  ring

theorem endpoint_margin {C : ℝ} (hc : 0 < C) :
    ∀ᶠ M : ℕ in atTop, ∀ a : ℝ, 0 < a →
      a ≤ exp (-1)*M*(1-(y M+z M+5*w M)/x M) →
      2/x M ≤ log (M/a)*(1-(log (cutoff M)+C)/x M)-1-C/x M := by
  have lp : 0 < log 32 := log_pos (by norm_num)
  filter_upwards [large_scales C,eventually_gt_atTop (0:ℕ),eventual_margin (add_pos lp hc)]
    with M hs hm h
  obtain ⟨hx,hy,hz,_⟩ := hs
  intro a ha bound
  have hh := h _ (endpoint_log (by exact_mod_cast hm : (0:ℝ) < M) ha bound)
  rw [log_cutoff hx (zero_lt_one.trans_le hy) (zero_lt_one.trans_le hz),add_assoc _ (log 32) C]
  exact hh.trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left lp.le) hx.le))


open Finset in
private theorem initial_mass {a M : ℕ} (ha : 0 < a) (ham : a ≤ M) :
    log ((M:ℝ)/a) ≤ ∑ n ∈ Icc a M, 1/(n:ℝ) := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast ha.trans_le ham
  have ap : 0 < (a:ℝ) := by positivity
  let F (n : ℕ) := log (n:ℝ)
  have h : (∑ n∈Icc a M, (F (n+1)-F n)) = log (((M:ℝ)+1)/a) := by
    rw [sum_Icc_sub ham F,log_div (by positivity) ap.ne']
    simp [F]
  apply (log_le_log (div_pos mp ap) (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) ap.le)).trans
  rw [← h]
  refine sum_le_sum fun n hn => ?_
  have np : 0 < (n:ℝ) := by exact_mod_cast ha.trans_le (mem_Icc.mp hn).1
  have l := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) np.ne',add_div, div_self np.ne',add_sub_cancel_left] at l
  simpa only [F,Nat.cast_add,Nat.cast_one] using l

open Finset in
/-- This implication requires an actual omitted-mass bound on F. -/
theorem reciprocal_margin {C : ℝ} (hc : 0 < C) :
    ∀ᶠ M : ℕ in atTop, ∀ a : ℕ, 0 < a → a ≤ M →
      (a:ℝ) ≤ exp (-1)*M*(1-(y M+z M+5*w M)/x M) →
      ∀ F : Finset ℕ, F ⊆ Icc a M →
      (∑ n ∈ F, 1/(n:ℝ)) ≤ log ((M:ℝ)/a)*((log (cutoff M)+C)/x M)+C/x M →
      1+2/x M ≤ ∑ n ∈ Icc a M \ F, 1/(n:ℝ) := by
  filter_upwards [endpoint_margin hc] with M h
  intro a ha ham bound F sub loss
  have hh := h a (by positivity) bound
  have sep := sum_sdiff sub (f:=fun n : ℕ => 1/(n:ℝ))
  linarith only [initial_mass ha ham,sep,loss,hh]

end
end Erdos287.Scheme12CompletionMargin
