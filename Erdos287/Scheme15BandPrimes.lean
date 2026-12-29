import Erdos287.Scheme15Interval

/-! Prime product and reciprocal cost on a fixed multiplicative interval. -/
namespace Erdos287.Scheme15Band
open Filter Finset Real Chebyshev
noncomputable section
set_option maxHeartbeats 1200000

theorem theta_margin :
    ∀ᶠ y : ℝ in atTop, y/2 ≤ Chebyshev.theta y := by
  have o := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).def
    (show (0:ℝ)<1/40 by norm_num)
  filter_upwards [eventually_ge_atTop 100,o] with y hy g
  have l := log_pos (show 1<y by linarith)
  have z := sqrt_nonneg y
  have yp : 0<y := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos l,← Real.sqrt_eq_rpow,abs_of_nonneg z] at g
  have h := Real.sq_sqrt yp.le
  have small : √y ≤ y := by nlinarith
  have v : log (y+2) ≤ log 2 + log y := by
    rw [← log_mul (by norm_num) yp.ne']
    exact log_le_log (by positivity) (by linarith)
  refine le_trans ?_ (theta_ge' (by linarith))
  nlinarith only [h,hy,g,small,v,log_two_lt_d9,log_two_gt_d9,mul_le_mul_of_nonneg_left g z,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le yp.le]

theorem on_interval {x : ℝ} (p : 1<x) (y : 8*x/2 ≤ Chebyshev.theta (8*x)) :
    ∃ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ x < r ∧ (r:ℝ) ≤ 8*x) ∧
      2*x ≤ log (∏ r ∈ R,r : ℕ) ∧ (∑ r ∈ R, (1:ℝ)/r) ≤ 16/log x := by
  let ps := fun z : ℝ => (Icc 0 ⌊z⌋₊).filter Nat.Prime
  let R := ps (8*x) \ ps x
  have sub : ps x ⊆ ps (8*x) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
  have w (r : ℕ) (h : r ∈ R) : r.Prime ∧ x < r ∧ (r:ℝ) ≤ 8*x := by
    obtain ⟨k,v⟩ := mem_sdiff.mp h
    obtain ⟨j,pr⟩ := mem_filter.mp k
    refine ⟨pr,lt_of_not_ge (fun z => v (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor z⟩,pr⟩)),?_⟩
    exact (Nat.cast_le.mpr (mem_Icc.mp j).2).trans (Nat.floor_le (by linarith))
  have id : (∑ r ∈ R, log (r:ℝ)) = Chebyshev.theta (8*x) - Chebyshev.theta x := by
    rw [theta_eq_sum_Icc,theta_eq_sum_Icc];exact sum_sdiff_eq_sub sub
  have xp := zero_lt_one.trans p
  have a := theta_le_log4_mul_x xp.le
  have b := theta_le_log4_mul_x (show 0≤8*x by positivity)
  have le : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  refine ⟨R,w,?_,?_⟩
  · rw [Nat.cast_prod,Real.log_prod (fun r h => Nat.cast_ne_zero.mpr (w r h).1.ne_zero)]
    nlinarith
  have l := log_pos p
  rw [le_div_iff₀ l]
  apply le_of_mul_le_mul_right _ xp
  rw [sum_mul,sum_mul]
  refine le_trans (b:=∑ r ∈ R,log (r:ℝ)) ?_ ?_
  · refine sum_le_sum fun r h => ?_
    have g := (w r h).2.1
    have rp := xp.trans g
    rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ rp]
    exact mul_le_mul (log_le_log xp g.le) g.le xp.le (log_pos (p.trans g)).le
  · nlinarith [Chebyshev.theta_nonneg x]

theorem prime_band : ∃ C : ℝ, 0<C ∧ ∀ᶠ p : ℕ in atTop, ∃ R : Finset ℕ,
    (∀ r ∈ R, r.Prime ∧ log p < r ∧ (r:ℝ) ≤ 8*log p) ∧ p^2 ≤ ∏ r ∈ R, r ∧
    (∑ r ∈ R, (1:ℝ)/r) ≤ C/log (log p) := by
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,o⟩ := eventually_atTop.mp theta_margin
  refine ⟨16,by norm_num,?_⟩
  filter_upwards [l.eventually_gt_atTop 1,l.eventually_ge_atTop N,eventually_ge_atTop 1]
    with p g big hp
  change 1 < log p at g
  change N ≤ log p at big
  obtain ⟨R,pr,h,b⟩ := on_interval g (o (8*log p) (by linarith))
  refine ⟨R,pr,?_,b⟩
  have z : 0 < ∏ r ∈ R, r := prod_pos fun r hr => (pr _ hr).1.pos
  have pl : 0<p := hp
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,← Real.log_le_log_iff (by positivity) (by positivity),log_pow]
  norm_num
  simpa only [Nat.cast_prod] using h

theorem base_size : ∀ᶠ p : ℕ in atTop, ∀ W : ℕ, (log p)^11 ≤ (W:ℝ) →
    p^2 ≤ Nat.lcmUpto (Scheme15Completion.cut W) := by
  obtain ⟨_,_,g⟩ := prime_band
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [g,l.eventually_ge_atTop (8^10)] with p r big W hi
  change (8:ℝ)^10 ≤ log p at big
  obtain ⟨R,h,v,_⟩ := r
  refine v.trans (Nat.le_of_dvd (Nat.lcmUpto_pos _) (prod_primes_dvd _
    (fun _ hr => (h _ hr).1.prime) ?_))
  intro q hq
  apply Scheme14Digit.member_lcm (h q hq).1.pos
  apply Nat.le_floor
  refine (h q hq).2.2.trans ?_
  have z : 0 < log p := by linarith
  rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (10:ℝ) = ↑(10:ℕ) by norm_num,Real.rpow_natCast,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right big (by positivity)) ?_
  rw [← pow_succ']
  exact hi

end
end Erdos287.Scheme15Band
