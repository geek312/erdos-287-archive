import Erdos287.Scheme13Subpower
import verification.entropy.Scheme13AllOrders

/-!
The pair test with a variable real cutoff. The list of primes, its multiples
and their predecessors are chosen before the unit fraction representation.
An explicit bound on the logarithm of the list lets the cutoff approach
the scale given by the full product of iterated logarithms.
-/
namespace Erdos287.Scheme14EnlargedPairTest
open Filter Finset Real Asymptotics Scheme13EntropyTheta Scheme13IteratedScale
open Scheme13PairObstruction Scheme13UnitSets Scheme9Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

def frontier (M : ℕ) : ℝ := x M * y M / scale (w M)
def exampleCut (M : ℕ) : ℝ := x M * y M / (scale (w M) * log (w M))

/-- The two inequalities needed to use one list for a real cutoff. -/
theorem rounded {M : ℕ} {u : ℝ} (hx : 3 ≤ x M) (hxM : 10*x M^4 ≤ M)
    (lo : x M ≤ u) (hi : u ≤ frontier M) :
    0 < ⌊u⌋₊ ∧ u ≤ (3:ℝ)*⌊u⌋₊ ∧ (3*⌊u⌋₊)^2 < M ∧
    x M ≤ ((3*⌊u⌋₊:ℕ):ℝ) ∧ ((3*⌊u⌋₊:ℕ):ℝ) ≤ x M ^ 3 := by
  have xp : 0 < x M := by linarith
  have up := xp.trans_le lo
  have s := zero_lt_one.trans_le (ge (w M))
  have top : (⌊u⌋₊:ℝ) ≤ x M ^ 2 := by
    refine ((Nat.floor_le up.le).trans hi).trans ?_
    rw [frontier,div_le_iff₀ s]
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg (x M)) (ge _))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le
  have cover : u ≤ (3:ℝ)*⌊u⌋₊ := by
    linarith only [Nat.lt_floor_add_one u,hx,lo]
  have pos : 0 < ⌊u⌋₊ := by
    have : 0 < (⌊u⌋₊:ℝ) := by linarith only [cover,up]
    exact_mod_cast this
  have sm : (3*(⌊u⌋₊:ℝ))^2 < M := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) top 2,hxM,pow_pos xp 4]
  refine ⟨pos,cover,by exact_mod_cast sm,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]; exact lo.trans cover
  · rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ,mul_comm (x M^2)]
    exact mul_le_mul hx top (Nat.cast_nonneg _) xp.le

/-- Uniform bound on the product of iterates over the rounded cofactor range. -/
theorem product_bound {M t : ℕ} (hx : 3 ≤ x M) (hy : 1 ≤ y M)
    (hz : 1 ≤ z M) (hw : 8 ≤ w M) (lb : x M ≤ t) (ub : (t:ℝ) ≤ x M^3) :
    y M ≤ log t ∧ log t ≤ 3*y M ∧ scale (third t) ≤ 25/16*scale (w M) := by
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have zp : 0 < z M := by linarith
  have wp : 0 < w M := by linarith
  have le : y M ≤ log t := log_le_log xp lb
  have lp := yp.trans_le le
  have le' : z M ≤ log (log t) := log_le_log yp le
  have p : log t ≤ 3*y M := by
    have l := log_le_log (xp.trans_le lb) ub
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
  refine ⟨le,p,?_⟩
  rw [triple (by linarith only [hx,lb]) (hy.trans le) (hz.trans le')]
  refine (mono r).trans ?_
  have quad := Scheme13ScaleRatio.quadratic (show 1 ≤ w M by linarith)
    (show w M ≤ 5/4*w M by linarith)
  apply le_of_mul_le_mul_right _ (pow_pos wp 2)
  linarith only [quad]


/-- One integer truncation simultaneously covers every cutoff up to the endpoint. -/
theorem uniform_at {M : ℕ} {v η : ℝ}
    (hx : 3 ≤ x M) (hy : 1 ≤ y M) (hz : 1 ≤ z M) (hw : 8 ≤ w M)
    (hxM : 10*x M^4 ≤ M) (hη : 0 < η) (hcost : 8*y M ≤ x M * η)
    (lo : x M ≤ v) (hi : v ≤ frontier M) (hs : v ≤ η/10000000 * frontier M) :
    ((charge M ⌊v⌋₊).card : ℝ) ≤ (M:ℝ)^η ∧
    ∀ u : ℝ, u ≤ v → ∀ A : Finset ℕ, ∀ h : Representation A, A.max' h.nonempty = M →
      forcedPairs M u ⊆ missing A h.nonempty ∪ charge M ⌊v⌋₊ := by
  obtain ⟨tp,hv,sm,lb,ub⟩ := rounded hx hxM lo hi
  refine ⟨?_,fun _ hu _ ha hm => pair_subset ha hm (hu.trans hv) sm tp⟩
  let t := 3*⌊v⌋₊
  have tl : 1 < t := by unfold t; omega
  have xp : 0 < x M := by linarith
  have yp : 0 < y M := by linarith
  have mp : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hxM
  have sp := zero_lt_one.trans_le (ge (w M))
  obtain ⟨p,q,r⟩ := product_bound (t:=t) hx hy hz hw lb ub
  have e := Scheme13AllOrders.list_bound tl (hy.trans p) M
  have bound : (t:ℝ) ≤ 3 * (η/10000000 * frontier M) := by
    unfold t
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((Nat.floor_le (xp.trans_le lo).le).trans hs)
      (by norm_num)
  have sum : log ((entropyList M t).card:ℝ) ≤ x M*η/2 := by
    refine e.trans ?_
    calc
      _ ≤ 1048676*((3*(η/10000000*frontier M))/y M)*(25/16*scale (w M)) := by
        have nn := zero_le_one.trans (ge (third (t:ℝ)))
        have nf : 0 ≤ frontier M := div_nonneg (mul_pos xp yp).le sp.le
        gcongr
      _ = (1048676*3*(25/16)/10000000)*x M*η := by
        unfold frontier
        field_simp
      _ ≤ _ := by linarith only [mul_pos xp hη]
  refine le_trans (show ((charge M ⌊v⌋₊).card:ℝ) ≤ 2*((entropyList M t).card:ℝ)*t
    by exact_mod_cast charge_bound M ⌊v⌋₊) ?_
  by_cases small : (entropyList M t).card = 0
  · rw [small,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have cp : 0 < ((entropyList M t).card:ℝ) := by positivity
  have tt : 0 < (t:ℝ) := by positivity
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) tt.ne',
    log_mul (by norm_num) cp.ne',log_rpow mp]
  change _ ≤ η*x M
  linarith only [sum,q,hcost,hy,log_two_lt_d9]

/-- The maximal test value for a chosen error exponent. -/
def endpoint (η : ℝ) (M : ℕ) := min 1 (η/10000000) * frontier M

theorem frontier_large {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, x M ≤ c * frontier M := by
  filter_upwards [xt.eventually_gt_atTop 0,zt.eventually_gt_atTop 0,
    wt.eventually_ge_atTop 1,yt.eventually (powers 2 (1/c))] with M hx hz hw hs
  change 1/c * z M^2 ≤ y M at hs
  rw [one_div,inv_mul_le_iff₀ hc] at hs
  have sp := zero_lt_one.trans_le (ge (w M))
  have s : scale (w M) ≤ c*y M :=
    (Scheme13ScaleRatio.square hw).trans
      ((pow_le_pow_left₀ (zero_le_one.trans hw) (show w M ≤ z M from log_le_self hz.le) 2).trans hs)
  rw [frontier,← mul_div_assoc,le_div_iff₀ sp]
  linarith only [mul_le_mul_of_nonneg_left s hx.le]

/-- The same charge set works for all real cutoffs at most the endpoint,
even if selected after seeing the representation. -/
theorem uniform_exception_list {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop,
      ((charge M ⌊endpoint η M⌋₊).card : ℝ) ≤ (M:ℝ)^η ∧
      ∀ u : ℝ, u ≤ endpoint η M → ∀ A : Finset ℕ, ∀ h : Representation A,
        A.max' h.nonempty = M →
          forcedPairs M u ⊆ missing A h.nonempty ∪ charge M ⌊endpoint η M⌋₊ := by
  have hc : 0 < min 1 (η/10000000) := by positivity
  filter_upwards [xt.eventually_ge_atTop 3,yt.eventually_ge_atTop 1,
    zt.eventually_ge_atTop 1,wt.eventually_ge_atTop 8,mt.eventually (powers 4 10),
    xt.eventually (powers 1 (8/η)),frontier_large hc]
    with M hx hy hz hw hxM hcost lo
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hη] at hcost
  have nn : 0 ≤ frontier M := div_nonneg
    (mul_nonneg (by linarith : 0 ≤ x M) (by linarith : 0 ≤ y M)) (zero_le_one.trans (ge _))
  exact uniform_at hx hy hz hw hxM hη hcost lo
    (mul_le_of_le_one_left nn (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) nn)


theorem below_endpoint {U : ℕ → ℝ} (hu : U =o[atTop] frontier)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ M : ℕ in atTop, U M ≤ endpoint η M := by
  have hc : 0 < min 1 (η/10000000) := by positivity
  filter_upwards [hu.bound hc,xt.eventually_ge_atTop 0,yt.eventually_ge_atTop 0]
    with M he hx hy
  have nn : 0 ≤ frontier M := div_nonneg (mul_nonneg hx hy) (zero_le_one.trans (ge _))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn] at he
  exact (le_abs_self _).trans he

/-- For every exponent the exceptional list works uniformly over all representations.
No growth or monotonicity assumption on U is needed in addition to the little-o bound. -/
theorem unconditional_enlarged_pair_test {U : ℕ → ℝ} (hu : U =o[atTop] frontier)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : Representation A, A.max' h.nonempty = M →
      ((forcedPairs M (U M)).card:ℝ) - (M:ℝ)^η ≤ (missing A h.nonempty).card := by
  filter_upwards [uniform_exception_list hη,below_endpoint hu hη] with M h le A ha hm
  obtain ⟨cost,sub⟩ := h
  have e := (card_le_card (sub (U M) le A ha hm)).trans (card_union_le _ _)
  have r := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add] at r
  linarith only [r,cost]

theorem necessary_sparsity {U : ℕ → ℝ} (hu : U =o[atTop] frontier)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ExceptionalMax M →
      ((forcedPairs M (U M)).card:ℝ) ≤ (M:ℝ)^η := by
  filter_upwards [unconditional_enlarged_pair_test hu hη] with M h ⟨A,ha,hm⟩
  have a := h A (of_exceptional ha) hm
  rw [(no_gaps (of_exceptional ha)).mp ha,card_empty,Nat.cast_zero] at a
  exact sub_nonpos.mp a

theorem example_small : exampleCut =o[atTop] frontier := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [xt.eventually_gt_atTop 0,yt.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp wt).eventually_ge_atTop (1/c)] with M xp yp h
  change 1/c ≤ log (w M) at h
  have lp := (by positivity : 0 < 1/c).trans_le h
  have sp := zero_lt_one.trans_le (ge (w M))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,exampleCut,frontier,abs_of_pos (by positivity),
    abs_of_pos (by positivity),div_mul_eq_div_div]
  rw [div_le_iff₀ lp]
  rw [div_le_iff₀ hc] at h
  have hh : 0 ≤ x M * y M / scale (w M) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h hh]

/-- The example dominates the former x*y/w² cutoff by a factor tending to infinity. -/
theorem example_gain :
    Tendsto (fun M => exampleCut M / Scheme13Subpower.threshold M) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [xt.eventually_gt_atTop 0,yt.eventually_gt_atTop 0,
    wt.eventually_gt_atTop 1,(tendsto_log_atTop.comp wt).eventually_ge_atTop 1,
    wt.eventually (powers 3 |c|)] with M xp yp hw hl hb
  change 1 ≤ log (w M) at hl
  have wp := zero_lt_one.trans hw
  have lp := zero_lt_one.trans_le hl
  have sp := zero_lt_one.trans_le (ge (w M))
  have eq : exampleCut M / Scheme13Subpower.threshold M =
      w M ^ 2 / (scale (w M) * log (w M)) := by
    unfold exampleCut Scheme13Subpower.threshold
    field_simp
  rw [eq,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
  change |c| * log (w M)^3 ≤ w M at hb
  rw [expand hw]
  calc
    _ ≤ |c| * (w M * log (w M)^2 * log (w M)) := by
      gcongr
      exact Scheme13ScaleRatio.square hl
    _ = w M * (|c| * log (w M)^3) := by ring
    _ ≤ _ := by simpa [sq] using mul_le_mul_of_nonneg_left hb wp.le

theorem example_large : ∀ᶠ M : ℕ in atTop, x M ≤ exampleCut M := by
  filter_upwards [example_gain.eventually_ge_atTop 3,Scheme13Subpower.range,
    xt.eventually_gt_atTop 0,yt.eventually_gt_atTop 0,wt.eventually_gt_atTop 0]
    with M h b xp yp wp
  have tp : 0 < Scheme13Subpower.threshold M := by unfold Scheme13Subpower.threshold; positivity
  refine b.2.2.2.1.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le tp.le) (by norm_num : (0:ℝ) ≤ 3)).trans
    ((le_div_iff₀ tp).mp h)

theorem example_pair_test {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : Representation A, A.max' h.nonempty = M →
      ((forcedPairs M (exampleCut M)).card:ℝ) - (M:ℝ)^η ≤ (missing A h.nonempty).card :=
  unconditional_enlarged_pair_test example_small hη

end
end Erdos287.Scheme14EnlargedPairTest

