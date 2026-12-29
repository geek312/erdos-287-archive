import Erdos287.Scheme13EntropyTheta
import verification.entropy.Scheme13AllOrders

/-! The cutoff from the full product, with the normalization of Scheme13LongerCut. -/
namespace Erdos287.Scheme13CompleteCut
open Filter Real Scheme13EntropyTheta Scheme13IteratedScale Scheme13ScaleRatio
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def D : ℝ := 2^25
def T (M : ℕ) := ⌊x M * y M / (D * scale (w M))⌋₊
def target (M : ℕ) := y M + z M - log (scale (w M)) - 18

theorem basic : ∀ᶠ M : ℕ in atTop,
    x M ≤ T M ∧ (T M:ℝ) ≤ x M ^ 2 ∧ target M ≤ log (T M+1:ℝ) ∧
    y M/2 ≤ target M ∧ target M ≤ 2*y M := by
  filter_upwards [xt.eventually_ge_atTop 1,yt.eventually_ge_atTop 72,
    zt.eventually_ge_atTop 1,wt.eventually_ge_atTop 1,
    yt.eventually (powers 2 (2*D)),yt.eventually (powers 1 8)]
    with M hx hy hz hw hsq hlin
  change 2*D*z M^2 ≤ y M at hsq
  rw [pow_one] at hlin
  change 8*z M ≤ y M at hlin
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have zp : 0 < z M := by linarith
  have wp : 0 < w M := by linarith
  have dp : 0 < D := by unfold D; positivity
  have wle : w M ≤ z M := log_le_self zp.le
  have dl : 1 ≤ D := by norm_num [D]
  have sp := zero_lt_one.trans_le (ge (w M))
  have prod : scale (w M) ≤ z M^2 := (square hw).trans (pow_le_pow_left₀ wp.le wle _)
  have ws : D * scale (w M) ≤ y M/2 := by
    linarith only [hsq,mul_le_mul_of_nonneg_left prod dp.le]
  have lo : x M+1 ≤ x M*y M/(D * scale (w M)) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul (by linarith : x M + 1 ≤ 2*x M) ws (by positivity)
      (by positivity)) (le_of_eq (by ring))
  have up : x M*y M/(D * scale (w M)) ≤ x M^2 := by
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le dl (ge _))).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le
  have floor : x M*y M/(D * scale (w M)) < (T M:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith only [floor,lo],(Nat.floor_le (by positivity)).trans up,?_,?_,?_⟩
  · have e := log_le_log (by positivity) floor.le
    rw [log_div (by positivity) (by positivity),log_mul xp.ne' yp.ne',
      log_mul dp.ne' sp.ne'] at e
    have hd : log D ≤ 18 := by
      rw [D,log_pow]; norm_num; linarith [log_two_lt_d9]
    change y M + z M - (log D + log (scale (w M))) ≤ _ at e
    unfold target
    linarith only [e,hd]
  · unfold target
    have s := log_le_log sp prod
    rw [log_pow,Nat.cast_ofNat] at s
    change log (scale (w M)) ≤ 2*w M at s
    linarith only [s,wle,hlin,hy,hz]
  · unfold target
    linarith only [hlin,log_nonneg (ge (w M)),hy]


theorem large_T : Tendsto (fun M => 3*T M) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_nat_floor_atTop.comp xt)
  filter_upwards [basic] with M h
  exact (Nat.floor_le_of_le h.1).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem common : ∀ᶠ M : ℕ in atTop,
    0 < T M ∧ (3*T M)^2 < M ∧ (log M)^8 ≤ (M:ℝ) := by
  filter_upwards [basic,xt.eventually_gt_atTop 0,mt.eventually (powers 4 10),
    mt.eventually (powers 8 1)] with M s hx hh hu
  change 10*x M^4 ≤ M at hh
  have h : 0 < T M := by exact_mod_cast hx.trans_le s.1
  have ss : (3*(T M:ℝ))^2 < M := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) s.2.1 2,hh,pow_pos hx 4]
  exact ⟨h,by exact_mod_cast ss,by simpa using hu⟩

theorem entropy_scale :
    ∀ᶠ M : ℕ in atTop,
      log (((Scheme9Paths.entropyList M (3*T M)).card):ℝ) ≤ x M/4 := by
  filter_upwards [basic,large_T.eventually (eventually_gt_atTop 1),
    xt.eventually_ge_atTop 3,yt.eventually_ge_atTop 1,zt.eventually_ge_atTop 1,
    wt.eventually_ge_atTop 8]
    with M h ht hx hy hz hw
  have sp := zero_lt_one.trans_le (ge (w M))
  let t := 3*T M
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have zp : 0 < z M := by linarith
  have wp : 0 < w M := by linarith
  have dp : 0 < D := by unfold D; positivity
  have lb : x M ≤ (t:ℝ) := h.1.trans (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (by decide)))
  have tp := xp.trans_le lb
  have le : y M ≤ log t := log_le_log xp lb
  have lp := yp.trans_le le
  have le' : z M ≤ log (log t) := log_le_log yp le
  have ub : (t:ℝ) ≤ x M^3 := by
    unfold t
    rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ,mul_comm (x M^2)]
    exact mul_le_mul hx h.2.1 (Nat.cast_nonneg _) xp.le
  have p : log t ≤ 3*y M := by
    have l := log_le_log tp ub
    rw [log_pow,Nat.cast_ofNat] at l
    exact l
  have q : log (log t) ≤ 3*z M := by
    have l := log_le_log lp p
    rw [log_mul (by norm_num) yp.ne'] at l
    change log (log t) ≤ log 3 + z M at l
    linarith only [l,hz,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have r : log (log (log t)) ≤ 5/4*w M := by
    have l := log_le_log (zp.trans_le le') q
    rw [log_mul (by norm_num) zp.ne'] at l
    change log (log (log t)) ≤ log 3 + w M at l
    linarith only [l,hw,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have e := Scheme13AllOrders.list_bound ht (hy.trans le) M
  have c : scale (third t) ≤ 25/16*scale (w M) := by
    rw [triple (by exact_mod_cast ht.le) (hy.trans le) (hz.trans le')]
    refine (mono r).trans ?_
    have u := quadratic (show 1 ≤ w M by linarith) (show w M ≤ 5/4*w M by linarith)
    apply le_of_mul_le_mul_right _ (pow_pos wp 2)
    linarith only [u]
  have small : (t:ℝ) ≤ 3*(x M*y M/(D * scale (w M))) := by
    unfold t
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  refine e.trans ?_
  calc
    _ ≤ 1048676 * ((3*(x M*y M/(D * scale (w M))))/y M) * (25/16*scale (w M)) := by
      have nn := zero_le_one.trans (ge (third (t:ℝ)))
      gcongr
    _ = ((1048676*3*(25/16))/D)*x M := by field_simp
    _ ≤ _ := by unfold D; linarith only [xp]

theorem small_list :
    ∀ᶠ M : ℕ in atTop, (Scheme9Paths.entropyList M (3*T M)).card ^ 4 ≤ M := by
  filter_upwards [entropy_scale,eventually_gt_atTop 0] with M hi hm
  let k := (Scheme9Paths.entropyList M (3*T M)).card
  by_cases hk : k = 0
  · change k^4 ≤ M
    simp [hk]
  have kp : 0 < (k:ℝ) := by positivity
  have mp : 0 < (M:ℝ) := by positivity
  change log (k:ℝ) ≤ log M/4 at hi
  have h : (k:ℝ)^4 ≤ M := by
    rw [← log_le_log_iff (by positivity) mp, log_pow, Nat.cast_ofNat]
    linarith only [hi]
  change k^4 ≤ M
  exact_mod_cast h


end
end Erdos287.Scheme13CompleteCut
