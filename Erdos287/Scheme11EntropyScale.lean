import Erdos287.Scheme11Entropy

/-! Substitution at a superlogarithmic cutoff for the one-step
reciprocal-subset entropy bound. All logarithms are natural. -/
namespace Erdos287.Scheme11EntropyScale
open Filter Real
open scoped Topology
noncomputable section

def T (M : ℕ) : ℕ := ⌊log M * log (log M) / log (log (log M))^2⌋₊

private theorem mt : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem ltend : Tendsto (fun M : ℕ => log M) atTop atTop :=
  tendsto_log_atTop.comp mt

private theorem ytend : Tendsto (fun M : ℕ => log (log M)) atTop atTop :=
  tendsto_log_atTop.comp ltend

private theorem ztend : Tendsto (fun M : ℕ => log (log (log M))) atTop atTop :=
  tendsto_log_atTop.comp ytend

private theorem powers (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, log x ^ n < b*x := by
  have h : Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds hb)] with x hx he
  exact (div_lt_iff₀ hx).mp he

private theorem sandwich :
    ∀ᶠ M : ℕ in atTop, log M ≤ (T M:ℝ) ∧ (T M:ℝ) ≤ log M ^ 2 := by
  filter_upwards [ltend.eventually_ge_atTop 1,ytend.eventually_ge_atTop 1,
    ztend.eventually_ge_atTop 1, ytend.eventually (powers 2 (by norm_num : (0:ℝ)<1/2))]
    with M hx hy hz hs
  let x := log M
  let y := log x
  let z := log y
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  change 1 ≤ z at hz
  change z^2 < 1/2*y at hs
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have low : x+1 ≤ x*y/z^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2*x)*(1/2*y) := mul_le_mul (by linarith) hs.le (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have up : x*y/z^2 ≤ x^2 := by
    refine (div_le_self (by positivity) (one_le_pow₀ hz)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le
  exact ⟨by change x ≤ (↑⌊x*y/z^2⌋₊:ℝ); linarith only [low,Nat.lt_floor_add_one (x*y/z^2)],
    (Nat.floor_le (by positivity : 0 ≤ x*y/z^2)).trans up⟩

theorem scales (N : ℕ) : ∀ᶠ M : ℕ in atTop,
    0 < T M ∧ N*T M ≤ M ∧ (3*T M)^2 < M ∧ log (M:ℝ) ≤ (T M:ℝ) := by
  filter_upwards [sandwich,ltend.eventually_ge_atTop 1,ltend.eventually_ge_atTop N,
    mt.eventually (powers 4 (by norm_num : (0:ℝ)<1/9))] with M s hx hn hh
  have p : 0 < T M := by
    exact_mod_cast (show 0 < (T M:ℝ) from (by linarith : 0 < log M).trans_le s.1)
  have a : (N:ℝ) ≤ T M := hn.trans s.1
  have b : (3*(T M:ℝ))^2 < M := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) s.2 2,hh]
  have c : (3*T M)^2 < M := by exact_mod_cast b
  have e : N ≤ T M := by exact_mod_cast a
  exact ⟨p,(Nat.mul_le_mul_right _ e).trans (by nlinarith),c,s.1⟩

theorem dilate_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun M : ℕ => d*T M) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_nat_floor_atTop.comp ltend)
  filter_upwards [sandwich] with M h
  exact (Nat.floor_le_of_le h.1).trans (Nat.le_mul_of_pos_left _ hd)

/-- Fixed multiplicative changes to the cutoff or to the entropy
constant are absorbed by the remaining iterated logarithm. -/
theorem entropy_scale {d : ℕ} (hd : 0 < d) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ M : ℕ in atTop,
      C*((d*T M:ℕ):ℝ) * (1 + log (log (d*T M:ℕ))) / log (d*T M:ℕ) ≤ log M / 4 := by
  filter_upwards [sandwich,ltend.eventually_ge_atTop 1,ltend.eventually_ge_atTop d,
    ytend.eventually_ge_atTop 1,ztend.eventually_ge_atTop 1,
    ztend.eventually_ge_atTop (16*C*d)] with M h hx hdM hy hz hcM
  let x := log M
  let y := log x
  let z := log y
  let t : ℝ := ↑(d*T M:ℕ)
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  change 1 ≤ z at hz
  change 16*C*d ≤ z at hcM
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have lo : x ≤ t := h.1.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hd))
  have hi : t ≤ x^3 := by
    change (↑(d*T M:ℕ):ℝ) ≤ x^3
    rw [Nat.cast_mul,pow_succ']
    exact mul_le_mul hdM h.2 (by positivity) xp.le
  have ll : y ≤ log t := log_le_log xp lo
  have lp : 0 < log t := yp.trans_le ll
  have lu : log t ≤ 3*y := by
    have l := log_le_log (xp.trans_le lo) hi
    rw [log_pow,Nat.cast_ofNat] at l
    exact l
  have top : 1 + log (log t) ≤ 4*z := by
    have l := log_le_log lp lu
    rw [log_mul (by norm_num) yp.ne'] at l
    change log (log t) ≤ log 3 + z at l
    linarith only [l, hz, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have small : t ≤ d*(x*y/z^2) := by
    unfold t
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
  change C*t*(1 + log (log t)) / log t ≤ x/4
  apply (div_le_iff₀ lp).mpr
  calc
    _ ≤ C*t*(4*z) := mul_le_mul_of_nonneg_left top (by unfold t; positivity)
    _ ≤ C*(d*(x*y/z^2))*(4*z) := by gcongr
    _ = (16*C*d)/z * (x/4*y) := by field_simp; ring
    _ ≤ 1 * (x/4*y) := mul_le_mul_of_nonneg_right ((div_le_one zp).mpr hcM) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left ll (by positivity)

open Scheme9Paths

theorem list_small :
    ∀ᶠ M : ℕ in atTop, (entropyList M (3*T M)).card ^ 4 ≤ M := by
  have d := dilate_tendsto (by decide : 0 < (3:ℕ))
  filter_upwards [d.eventually Scheme11Entropy.entropyList_log,
    entropy_scale (by decide : 0 < (3:ℕ)) (by norm_num : (0:ℝ) < 20),
    d.eventually (ltend.eventually_ge_atTop 1),eventually_gt_atTop 0] with M hl hs hp hm
  let t := 3*T M
  let k := (entropyList M t).card
  by_cases hk : k = 0
  · change k^4 ≤ M
    simp [hk]
  have kp : 0 < (k:ℝ) := by positivity
  have mp : 0 < (M:ℝ) := by positivity
  have lp : 0 ≤ log t := (by norm_num : (0:ℝ) ≤ 1).trans hp
  have hi : log (k:ℝ) ≤ log M/4 := by
    refine (hl M).trans (le_trans ?_ hs)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) lp
  have h : (k:ℝ)^4 ≤ M := by
    rw [← log_le_log_iff (by positivity) mp, log_pow, Nat.cast_ofNat]
    linarith only [hi]
  change k^4 ≤ M
  exact_mod_cast h

end
end Erdos287.Scheme11EntropyScale
