import Erdos287.Scheme16Build

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme16Census Scheme15Band Scheme13EntropyTheta Scheme13UnitSets Scheme13PairObstruction
noncomputable section
set_option maxHeartbeats 1600000

variable {M : ℕ} {A : Finset ℕ}

def Sharp (M : ℕ) (A : Finset ℕ) (h : A.Nonempty) : Prop :=
  exp (-1)*(1-(y M+z M+4*w M+10000)/x M) ≤ (A.min' h:ℝ)/M ∧
  1-exp (-1)-(1-2*exp (-1))*((y M+z M+10000*w M)/x M) ≤ (A.card:ℝ)/M

theorem log_width :
    ∀ᶠ M : ℕ in atTop, 1 ≤ w M ∧
      rate M ≤ (y M+z M+4*w M+32)*unit M := by
  filter_upwards [xt.eventually_gt_atTop 1,yt.eventually_gt_atTop 1,
    zt.eventually_gt_atTop 1,wt.eventually_ge_atTop 1] with M hx hy hz hw
  refine ⟨hw, mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (zero_le_one.trans hx.le))⟩
  have xp := zero_lt_one.trans hx
  have yp := zero_lt_one.trans hy
  have zp := zero_lt_one.trans hz
  rw [show 2*F₀ M = 32*x M*y M*(z M)^4 by unfold F₀ z y x;ring,
    log_mul (by positivity) (by positivity),log_mul (by positivity) yp.ne',
    log_mul (by positivity) xp.ne',log_pow]
  push_cast
  unfold w z y x
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

theorem Built.size (q : Built M A) (s : Scale M) (c : Census M) :
    1-exp (-1)-(1-2*exp (-1))*rate M-2000*unit M ≤ (A.card:ℝ)/M := by
  have b : B M (start M) ⊆ Icc (start M) M := filter_subset _ _
  have t : smooth M = Icc (start M) M \ B M (start M) := by simpa using (init_eq M ∅).symm
  have e : ((smooth M \ A).card:ℝ) =
      ((M:ℝ)+1-start M)-(B M (start M)).card-(A.card:ℝ) := by
    rw [card_sdiff_of_subset q.sub,Nat.cast_sub (card_le_card q.sub),t,
      card_sdiff_of_subset b,Nat.cast_sub (card_le_card b),Nat.card_Icc,
      Nat.cast_sub (s.nat.2.trans (Nat.le_succ _)),Nat.cast_succ]
  have pay := q.cost
  rw [e] at pay
  have mp := zero_lt_one.trans s.win.mp
  rw [le_div_iff₀ mp]
  have ep := exp_pos (-1)
  have v := exp_bounds.2
  have r := s.r
  have u := s.up
  have dr : rate M ≤ shift M := by unfold shift;linarith
  have ru : rate M ≤ 1 := by linarith [s.k,s.bs.2.2.1]
  have err : shift M*rate M ≤ unit M :=
    (mul_le_mul_of_nonneg_left dr (r.trans dr)).trans (by rw [← sq];exact s.sm)
  have p := mul_le_mul_of_nonneg_right s.point.2.2.2 (sub_nonneg.mpr ru)
  have t₁ := mul_le_mul_of_nonneg_right err (mul_pos ep mp).le
  have t₂ := mul_le_mul_of_nonneg_right dr (mul_pos ep mp).le
  have t₃ := mul_le_mul_of_nonneg_right v (mul_pos u mp).le
  linarith only [p,t₁,t₂,t₃,pay,s.bad_price c,mul_pos u mp]

theorem Built.sharp (q : Built M A) (s : Scale M) (c : Census M)
    (width : 1 ≤ w M ∧ rate M ≤ (y M+z M+4*w M+32)*unit M)
    (h : A.Nonempty) : Sharp M A h := by
  have mp := zero_lt_one.trans s.win.mp
  have up := s.up
  have ep := exp_bounds
  have l := (mem_Icc.mp (mem_filter.mp (q.sub (A.min'_mem h))).1).1
  have r := width.2
  have v := width.1
  constructor
  · rw [le_div_iff₀ mp,div_eq_mul_one_div _ (x M)]
    change exp (-1)*(1-(y M+z M+4*w M+10000)*unit M)*M ≤ _
    have d : shift M+300*unit M ≤ (y M+z M+4*w M+10000)*unit M := by
      unfold shift
      linarith
    have e := mul_le_mul_of_nonneg_right d (mul_pos (exp_pos (-1)) mp).le
    have f := mul_le_mul_of_nonneg_right ep.1.le (mul_pos up mp).le
    linarith only [s.point.2.2.1,e,f,s.big,Nat.cast_le (α:=ℝ) |>.mpr l]
  · apply le_trans _ (q.size s c)
    rw [div_eq_mul_one_div _ (x M)]
    change 1-exp (-1)-(1-2*exp (-1))*((y M+z M+10000*w M)*unit M) ≤ _
    have d : rate M+8000*unit M ≤ (y M+z M+10000*w M)*unit M := by
      linarith only [r,mul_le_mul_of_nonneg_right v up.le,up]
    have f : 1/4 ≤ 1-2*exp (-1) := by linarith [ep.2]
    linarith only [mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 1-2*exp (-1)),
      mul_le_mul_of_nonneg_right f up.le]

end
end Erdos287.Scheme16
