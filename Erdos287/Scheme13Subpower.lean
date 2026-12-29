import Erdos287.Scheme13LongerCut
import Erdos287.Scheme13PairObstruction

/-! For the real cutoff of Note IV, even the total price of the
exception list is subpolynomial. The cofactor cutoff used in the list
is an integer and covers the real threshold without losing boundary rows. -/
namespace Erdos287.Scheme13Subpower
open Finset Filter Real Scheme9Paths Scheme13EntropyTheta Scheme13PairObstruction
open scoped Topology Classical
noncomputable section

def threshold (M : ℕ) : ℝ := x M*y M/w M^2
def trunc (M : ℕ) := ⌊threshold M⌋₊

theorem range : ∀ᶠ M : ℕ in atTop,
    0 < trunc M ∧ threshold M ≤ (3:ℝ)*trunc M ∧ (3*trunc M)^2 < M ∧
    x M ≤ ((3*trunc M:ℕ):ℝ) ∧ ((3*trunc M:ℕ):ℝ) ≤ x M ^ 3 := by
  filter_upwards [xt.eventually_ge_atTop 3,yt.eventually_ge_atTop 1,
    zt.eventually_ge_atTop 1,wt.eventually_ge_atTop 1,
    yt.eventually (powers 2 2),mt.eventually (powers 4 10)]
    with M hx hy hz hw hs hM
  change 2 * z M^2 ≤ y M at hs
  change 10*x M^4 ≤ M at hM
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have zp : 0 < z M := by linarith
  have wp : 0 < w M := by linarith
  have lo : x M+1 ≤ threshold M := by
    have le := pow_le_pow_left₀ wp.le (show w M ≤ z M from log_le_self zp.le) 2
    rw [threshold,le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul (by linarith only [hx] : x M+1 ≤ 2*x M)
      (by linarith only [le,hs] : w M^2 ≤ y M/2) (sq_nonneg _) (by positivity)) ?_
    exact le_of_eq (by ring)
  have hi : threshold M ≤ x M^2 := by
    refine (div_le_self (mul_pos xp yp).le (one_le_pow₀ hw (n:=2))).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le
  have med : threshold M < (trunc M:ℝ)+1 := Nat.lt_floor_add_one _
  have tl : x M ≤ trunc M := by linarith only [lo,med]
  have tu : (trunc M:ℝ) ≤ x M^2 :=
    (Nat.floor_le (by linarith only [lo,xp] : 0 ≤ threshold M)).trans hi
  have tp : 0 < trunc M := by exact_mod_cast xp.trans_le tl
  have sm : (3*(trunc M:ℝ))^2 < M := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) tu 2,hM,pow_pos xp 4]
  refine ⟨tp,by linarith only [med,hx,tl],by exact_mod_cast sm,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]; linarith only [tl,hx]
  · rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ,mul_comm (x M^2)]
    exact mul_le_mul hx tu (Nat.cast_nonneg _) xp.le

theorem log_span {M t : ℕ} (hx : 3 ≤ x M) (hy : 1 ≤ y M) (hz : 1 ≤ z M)
    (hw : 1 ≤ w M) (hv : 1 ≤ log (w M)) (lb : x M ≤ t) (ub : (t:ℝ) ≤ x M^3) :
    y M ≤ log t ∧ log t ≤ 3*y M ∧ z M ≤ log (log t) ∧
    log (log (log t)) ≤ 3*w M ∧ log (3*w M) ≤ 3*log (w M) := by
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have zp : 0 < z M := by linarith
  have wp : 0 < w M := by linarith
  have tp := xp.trans_le lb
  have le : y M ≤ log t := log_le_log xp lb
  have lp := yp.trans_le le
  have le' : z M ≤ log (log t) := log_le_log yp le
  have p : log t ≤ 3*y M := by
    have l := log_le_log tp ub
    rw [log_pow,Nat.cast_ofNat] at l
    exact l
  have q : log (log t) ≤ 3*z M := by
    have l := log_le_log lp p
    rw [log_mul (by norm_num) yp.ne'] at l
    change log (log t) ≤ log 3 + z M at l
    linarith only [l,hz,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  refine ⟨le,p,le',?_,?_⟩
  · have l := log_le_log (zp.trans_le le') q
    rw [log_mul (by norm_num) zp.ne'] at l
    change log (log (log t)) ≤ log 3 + w M at l
    linarith only [l,hw,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  · rw [log_mul (by norm_num) wp.ne']
    linarith only [hv,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem bill {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (2:ℝ)*(entropyList M (3*trunc M)).card*((3*trunc M:ℕ):ℝ)
      ≤ (M:ℝ)^ε := by
  filter_upwards [range,xt.eventually_ge_atTop 3,yt.eventually_ge_atTop 1,
    zt.eventually_ge_atTop 1,wt.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp wt).eventually_ge_atTop 1,xt.eventually (powers 1 (8/ε)),
    wt.eventually (powers 2 (2000000/ε)),mt.eventually_gt_atTop 0]
    with M h hx hy hz hw hv h1 h2 mp
  change 1 ≤ log (w M) at hv
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ he] at h1
  change 8*y M ≤ x M*ε at h1
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at h2
  change 2000000*log (w M)^2 ≤ w M*ε at h2
  obtain ⟨tp,_,_,lb,ub⟩ := h
  let t := 3*trunc M
  have tl : 1 < t := by unfold t; omega
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have wp : 0 < w M := by linarith
  obtain ⟨p,q,r,s,v⟩ := log_span (t:=t) hx hy hz hw hv lb ub
  have e := Scheme13SecondEntropy.list_bound tl (hy.trans p) (hz.trans r)
    (by linarith : 1 ≤ 3*w M) s (by linarith : 1 ≤ 3*log (w M)) v M
  have hi : (t:ℝ) ≤ 3*(x M*y M/w M^2) := by
    unfold t trunc threshold
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have sum : log ((entropyList M t).card:ℝ) ≤ x M*ε/2 := by
    refine e.trans ?_
    calc
      _ ≤ 10100*((3*(x M*y M/w M^2))/y M)*(3*w M*(3*log (w M))^2) := by gcongr
      _ = 818100*x M*log (w M)^2/w M := by field_simp; norm_num
      _ ≤ _ := by
        rw [div_le_iff₀ wp]
        linarith only [mul_le_mul_of_nonneg_left h2 xp.le,mul_nonneg xp.le (sq_nonneg (log (w M)))]
  by_cases small : (entropyList M t).card = 0
  · change 2*((entropyList M t).card:ℝ)*t ≤ _
    rw [small,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have cp : 0 < ((entropyList M t).card:ℝ) := by positivity
  have tt : 0 < (t:ℝ) := by positivity
  change 2*((entropyList M t).card:ℝ)*t ≤ _
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) tt.ne',
    log_mul (by norm_num) cp.ne',log_rpow mp]
  change _ ≤ ε*x M
  linarith only [sum,q,h1,hy,log_two_lt_d9]

theorem common_list {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∃ B : Finset ℕ, (B.card:ℝ) ≤ (M:ℝ)^ε ∧
      ∀ A : Finset ℕ, ∀ h : Scheme13UnitSets.Representation A, A.max' h.nonempty = M →
        forcedPairs M (threshold M) ⊆ missing A h.nonempty ∪ B := by
  filter_upwards [bill he,range] with M h u
  obtain ⟨tp,hu,small,_⟩ := u
  exact ⟨charge M (trunc M),le_trans (by exact_mod_cast charge_bound M (trunc M)) h,
    fun _ ha hm => pair_subset ha hm hu small tp⟩

theorem note_IV_pair_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : Scheme13UnitSets.Representation A,
      A.max' h.nonempty = M → ((forcedPairs M (threshold M)).card:ℝ) - (M:ℝ)^ε ≤
      (missing A h.nonempty).card := by
  filter_upwards [common_list he] with M u A ha hm
  obtain ⟨B,hB,s⟩ := u
  have e := (card_le_card (s A ha hm)).trans (card_union_le _ _)
  have r := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add] at r
  linarith only [r,hB]

theorem necessary_sparsity {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ExceptionalMax M →
      ((forcedPairs M (threshold M)).card:ℝ) ≤ (M:ℝ)^ε := by
  filter_upwards [note_IV_pair_bound he] with M h ⟨A,ha,hm⟩
  have a := h A (Scheme13UnitSets.of_exceptional ha) hm
  rw [(no_gaps (Scheme13UnitSets.of_exceptional ha)).mp ha,card_empty,Nat.cast_zero] at a
  exact sub_nonpos.mp a


end
end Erdos287.Scheme13Subpower
