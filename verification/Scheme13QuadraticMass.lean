import verification.Scheme13MassSlice

/-! Complete the square for a segment of reciprocal mass w. The
transition occurs at exp(-w) = D. -/
namespace Erdos287.Scheme13QuadraticMass
open Real
noncomputable section
set_option maxHeartbeats 1550000
variable {D d w v x y z ε : ℝ}

def gain (D v : ℝ) := (1-v^2+(max (D-v) 0)^2)/2

theorem endpoint (u : v ≤ 1) : gain 1 v = 1-v := by
  rw [gain,max_eq_left (sub_nonneg.mpr u)]; ring

theorem original (bl : 1/3 ≤ d) :
    gain (exp 1*d) (exp (-1)) = Scheme13FamilyDensity.countCut d := by
  have h : exp (-1) ≤ exp 1*d := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos 1)]
    have e := exp_one_gt_d9
    linarith only [mul_le_mul_of_nonneg_right bl (sq_nonneg (exp 1)),
      show 3 < (exp 1)^2 by nlinarith]
  rw [gain,max_eq_left (sub_nonneg.mpr h),Scheme13FamilyDensity.countCut,
    exp_neg,show (2:ℝ) = 1+1 by norm_num,exp_add]
  field_simp
  ring

theorem positive (h : 0 < w) (D : ℝ) : 0 < gain D (exp (-w)) := by
  have t := exp_pos (-w)
  have u := exp_lt_one_iff.mpr (neg_neg_of_pos h)
  unfold gain
  nlinarith only [sq_nonneg (max (D-exp (-w)) 0),mul_pos (sub_pos.mpr u)
    (show 0 < 1+exp (-w) by positivity)]

theorem stable (du : D ≤ 1) (vp : 0 ≤ v) (e : 0 ≤ ε) :
    gain D v-ε ≤ gain (D-ε) v := by
  let m := max (D-v) 0
  let n := max (D-ε-v) 0
  have u : m ≤ 1 := max_le (by linarith) zero_le_one
  have q : n ≤ m := max_le_max (by linarith) le_rfl
  have k : m ≤ n+ε := by
    have z : D-ε-v ≤ n := le_max_left _ _
    have np : 0 ≤ n := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have t : (m-n)*(m+n) ≤ ε*2 := mul_le_mul (by linarith) (by linarith)
    (add_nonneg (le_max_right _ _) (le_max_right _ _)) e
  change (1-v^2+m^2)/2-ε ≤ (1-v^2+n^2)/2
  linarith only [t]

theorem square (yp : 0 < y) (l : d*y ≤ z) (v : ℝ) :
    (max (d-v) 0)^2*y^2 ≤ (z-v*y)^2 := by
  rcases le_total (d-v) 0 with q|q
  · rw [max_eq_right q]; simpa using sq_nonneg (z-v*y)
  rw [max_eq_left q,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg q yp.le) (by linarith) 2

theorem cardinal {a n k : ℝ} (yp : 0 < n)
    (l : d*n ≤ exp w*(a-1))
    (z : exp (2*w)*(a-1)^2 < n*(2*(a-1)+2*k-n)) :
    gain d (exp (-w))*n < k := by
  have eq : exp (-w)*(exp w*(a-1)) = a-1 := by rw [← mul_assoc,← exp_add]; simp
  have e : exp (2*w)*(a-1)^2 = (exp w*(a-1))^2 := by
    rw [two_mul,exp_add,mul_pow,pow_two (exp w)]
  rw [e] at z
  have u := square yp l (exp (-w))
  unfold gain
  apply lt_of_mul_lt_mul_right _ yp.le
  linarith only [u,z,congrArg (fun t : ℝ => t*n) eq]

theorem offset {p q m a n c : ℝ} (cp : 0 < c) (cu : exp 1*c ≤ 1)
    (hm : exp (1-q)*(n-1) ≤ m) (ha : exp 1*(c*m) ≤ exp (1-p)*a)
    (nm : 1+exp (q-p) ≤ ε*n) :
    (exp 1*c-ε)*n ≤ exp (q-p)*(a-1) := by
  have u := mul_le_mul_of_nonneg_left hm (show 0 ≤ exp 1*c by positivity)
  have t : exp 1*c*(n-1) ≤ exp (q-p)*a := by
    apply le_of_mul_le_mul_left _ (exp_pos (1-q))
    rw [← mul_assoc (exp (1-q)) (exp (q-p)),← exp_add,show 1-q+(q-p) = 1-p by ring]
    linarith only [ha,u]
  linarith only [t,cu,nm]

end
end Erdos287.Scheme13QuadraticMass
