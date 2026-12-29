import Erdos287.Scheme13EntropyTheta
import Erdos287.Scheme13SecondEntropy

/-! A longer cutoff made possible by the third entropy estimate. -/
namespace Erdos287.Scheme13LongerCut
open Filter Real Scheme13EntropyTheta
open scoped Topology
noncomputable section

def D : ℝ := 2^18
def T (M : ℕ) := ⌊x M * y M / (D*w M*(log (w M))^2)⌋₊
def target (M : ℕ) := y M + z M - log (w M) - 2*log (log (w M)) - 18

theorem basic : ∀ᶠ M : ℕ in atTop,
    x M ≤ T M ∧ (T M:ℝ) ≤ x M ^ 2 ∧ target M ≤ log (T M+1:ℝ) ∧
    y M/2 ≤ target M ∧ target M ≤ 2*y M := by
  filter_upwards [xt.eventually_ge_atTop 1,yt.eventually_ge_atTop 72,
    zt.eventually_ge_atTop 1,wt.eventually_ge_atTop 1,
    yt.eventually (powers 2 (2*D)),yt.eventually (powers 1 8),
    wt.eventually (powers 2 1),(tendsto_log_atTop.comp wt).eventually_ge_atTop 1]
    with M hx hy hz hw hsq hlin hs hv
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
  change 1 ≤ log (w M) at hv
  change 1 * log (w M)^2 ≤ w M at hs
  have vp : 0 < log (w M) := by linarith
  have prod : w M*log (w M)^2 ≤ z M^2 := by
    refine le_trans (mul_le_mul wle (show log (w M)^2 ≤ z M by
      linarith only [hs,wle]) (sq_nonneg _) zp.le) (by rw [sq])
  have ws : D*w M*(log (w M))^2 ≤ y M/2 := by
    linarith only [hsq,mul_le_mul_of_nonneg_left prod dp.le]
  have lo : x M+1 ≤ x M*y M/(D*w M*(log (w M))^2) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul (by linarith : x M + 1 ≤ 2*x M) ws (by positivity)
      (by positivity)) (le_of_eq (by ring))
  have up : x M*y M/(D*w M*(log (w M))^2) ≤ x M^2 := by
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le dl hw)
      (one_le_pow₀ hv))).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le
  have floor : x M*y M/(D*w M*(log (w M))^2) < (T M:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith only [floor,lo],(Nat.floor_le (by positivity)).trans up,?_,?_,?_⟩
  · have e := log_le_log (by positivity) floor.le
    rw [log_div (by positivity) (by positivity),log_mul xp.ne' yp.ne',
      log_mul (by positivity) (by positivity),log_mul dp.ne' wp.ne',log_pow,Nat.cast_ofNat] at e
    have hd : log D ≤ 18 := by
      rw [D,log_pow]; norm_num; linarith [log_two_lt_d9]
    change y M + z M - (log D + log (w M) + 2*log (log (w M))) ≤ _ at e
    unfold target
    linarith only [e,hd]
  · unfold target
    linarith only [log_le_self vp.le,log_le_self wp.le,wle,hlin,hy,hz]
  · unfold target
    linarith only [hlin,log_nonneg hv,hv,hy]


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
    wt.eventually_ge_atTop 8,(tendsto_log_atTop.comp wt).eventually_ge_atTop 1]
    with M h ht hx hy hz hw hv
  change 1 ≤ log (w M) at hv
  have vp : 0 < log (w M) := by linarith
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
  have r' : log (5/4*w M) ≤ 5/4*log (w M) := by
    rw [log_mul (by norm_num) wp.ne']
    linarith only [hv,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  have e := Scheme13SecondEntropy.list_bound (t:=t) ht (hy.trans le)
    (hz.trans le') (by linarith : 1 ≤ 5/4*w M) r (by linarith : 1 ≤ 5/4*log (w M)) r' M
  have small : (t:ℝ) ≤ 3*(x M*y M/(D*w M*(log (w M))^2)) := by
    unfold t
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  refine e.trans ?_
  calc
    _ ≤ 10100 * ((3*(x M*y M/(D*w M*(log (w M))^2)))/y M) * (5/4*w M*(5/4*log (w M))^2) := by gcongr
    _ = ((10100*3*(5/4)^3)/D)*x M := by field_simp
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
end Erdos287.Scheme13LongerCut
