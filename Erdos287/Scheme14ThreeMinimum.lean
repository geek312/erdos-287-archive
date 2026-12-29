import Erdos287.Scheme14ThreeAScale

/-! A dimension lower bound for a specified numerical test only.
The tilt has breadth K/14, one marked coordinate, and exponent at most
−19. The constants here do not bound arbitrary sieve weights. -/
namespace Erdos287.Scheme14ThreeMinimum
open Real
noncomputable section

def dimension (r : ℕ) : ℝ := 3*2^r
def breadth (r : ℕ) : ℝ := dimension r/14
def correction : ℝ := 20/14 - 2/5

variable {b δ μ W σ : ℝ} {r : ℕ}

/-- Optimizing over the auxiliary exponent b at level 19/20.
The quadratic 6b−79.93(19/20−b)(3b−2) has negative discriminant. -/
theorem floor_ratio (hb : 2/3 < b) (hd : 0 < δ)
    (level : b+2*δ ≤ 19/20) (margin : 3*b/(3*b-2) < μ) :
    7993/100 < μ/δ := by
  have t : 0 < 3*b-2 := by linarith
  have q : (7993/100)*(19/20-b)*(3*b-2) < 6*b := by
    linarith only [sq_nonneg (6*(7993/100)*b+6-(7993/100)*(3*(19/20)+2))]
  rw [lt_div_iff₀ hd]
  apply lt_of_mul_lt_mul_right _ t.le
  linarith only [q,(div_lt_iff₀ t).mp margin,mul_le_mul_of_nonneg_right level t.le]

theorem cauchy_floor (h : 7993/100 < log (dimension r)) : 114 ≤ r := by
  by_contra! u
  have k : (r:ℝ) ≤ 113 := by exact_mod_cast (show r ≤ 113 by omega)
  have le : (r:ℝ)*log 2 ≤ 113*0.6931471808 :=
    mul_le_mul k log_two_lt_d9.le (by positivity) (by norm_num)
  have t : log 3 ≤ 1/2 + log 2 := by
    rw [show (3:ℝ) = (3/2)*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)/2)]
  rw [dimension,log_mul (by norm_num) (by positivity),log_pow] at h
  linarith only [le,h,t,log_two_lt_d9]

theorem width_ceiling (hr : r ≤ 119) : log (breadth r) ≤ 809441/10000 := by
  have hw : breadth r ≤ (6/7)*2^117 := by
    have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
    unfold breadth dimension
    rw [show (2:ℝ)^119 = 2^2 * 2^117 from pow_add 2 2 117] at z
    linarith only [z]
  have dy : (2:ℝ)^147 * 6^661 ≤ 7^661 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^147 * 6^661 ≤ 7^661)
  have q := log_le_log (by positivity) dy
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at q
  have wp : 0 < breadth r := by unfold breadth dimension; positivity
  have t := log_le_log wp hw
  rw [log_mul (by norm_num) (by positivity),log_pow,log_div (by norm_num) (by norm_num)] at t
  norm_num only [Nat.cast_ofNat] at q t
  linarith only [q,t,log_two_lt_d9]

private theorem comparison (w : 1 < W) (u : log W ≤ 809441/10000) :
    log W ^ 2 / (log W + correction*(1-1/W)) ≤ 7993/100 := by
  have pos := log_pos w
  have wp := zero_lt_one.trans w
  have q : 0 < 1-1/W := sub_pos.mpr ((div_lt_one wp).mpr w)
  unfold correction
  rw [div_le_iff₀ (by positivity)]
  by_cases small : W ≤ 10000
  · have z := log_le_log wp (small.trans (by norm_num : (10000:ℝ) ≤ 2^14))
    rw [log_pow, Nat.cast_ofNat] at z
    have l : log W ≤ 10 := by linarith only [z,log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left l pos.le,pos,q]
  · have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10000) (le_of_not_ge small)
    linarith only [mul_le_mul_of_nonneg_left u pos.le,u,h]

/-- The quotient test after elimination of the scale parameter. -/
theorem minimum (hb : 2/3 < b) (hd : 0 < δ)
    (level : b+2*δ ≤ 19/20) (margin : 3*b/(3*b-2) < μ)
    (w : 1 < breadth r)
    (test : μ/δ ≤ log (breadth r)^2 /
      (log (breadth r) + correction*(1-1/breadth r))) :
    120 ≤ r := by
  by_contra! hr
  exact (floor_ratio hb hd level margin).not_ge
    (test.trans (comparison w (width_ceiling (by omega))))

/-- Write σ = K h. The model pays one extra unit in the tilt exponent
for the marked coordinate. -/
structure Test (r : ℕ) (b δ μ σ : ℝ) : Prop where
  aux : 2/3 < b
  positive : 0 < δ
  level : b+2*δ ≤ 19/20
  margin : 3*b/(3*b-2) < μ
  width : 1 < breadth r
  score : μ*(1-1/breadth r) ≤ σ*log (breadth r)^2
  tilt : σ*(log (breadth r)/(1-1/breadth r)+correction) ≤ δ

theorem Test.lower (t : Test r b δ μ σ) : 120 ≤ r := by
  apply minimum t.aux t.positive t.level t.margin t.width
  have wp := zero_lt_one.trans t.width
  have q : 0 < 1-1/breadth r := sub_pos.mpr ((div_lt_one wp).mpr t.width)
  have y := log_pos t.width
  have c : 0 < correction := by norm_num [correction]
  have d := add_pos y (mul_pos c q)
  have u := mul_le_mul_of_nonneg_right t.tilt q.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ q.ne'] at u
  rw [div_le_div_iff₀ t.positive d]
  apply le_of_mul_le_mul_right _ q
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (log (breadth r))),
    mul_le_mul_of_nonneg_right t.score d.le]


theorem attainable :
    Test 120 (796/1000) (7692/100000) (6186/1000) (1/1076) := by
  have logs := Scheme14ThreeADimensions.span_log (W:=breadth 120) (by
    norm_num [breadth,dimension,Scheme12FarCDF.dy])
  have w : 1 < breadth 120 := by norm_num [breadth,dimension]
  have u : 999999/1000000 ≤ 1-1/breadth 120 := by norm_num [breadth,dimension]
  have z : 1-1/breadth 120 ≤ 1 := sub_le_self _ (one_div_pos.mpr (zero_lt_one.trans w)).le
  have l : log (breadth 120)/(1-1/breadth 120) ≤ 8165/100 := by
    rw [div_le_iff₀ (by linarith only [u])]
    linarith only [u,logs.2]
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,w,?_,?_⟩
  · linarith only [z,pow_le_pow_left₀ (by norm_num) logs.1 2]
  · unfold correction
    linarith only [l]

end
end Erdos287.Scheme14ThreeMinimum
