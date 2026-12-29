import Erdos287.Scheme15SmallDefs

/-! The small moduli are covered by the unconditional prime-counting
mean theorem, uniformly in the moving endpoint. -/
namespace Erdos287.Scheme15Spectral
open Real Filter Finset ElliottHalberstamConjecture
noncomputable section
set_option maxHeartbeats 1100000

theorem small_bv {α : ℝ} (h : 0<α) (a d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ z, Small α a d X z →
      |z| ≤ C*X/(log X)^a := by
  let k := d+2*a
  let θ := (1:ℝ)/2-α/2
  obtain ⟨C,cp,bv⟩ := Erdos287GapTheory.primeCountingBV θ (by unfold θ;linarith)
    ((k+1:ℕ):ℝ) (by positivity)
  refine ⟨√(1+C*2^k),by positivity,?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with X lx
  change 2 ≤ log X at lx
  intro z hz
  obtain ⟨y,hy,yx,ly,ineq⟩ := hz
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have yp : 0 < (y:ℝ) := by exact_mod_cast (show 0<y by omega)
  have lp : 0 < log X := by linarith
  have l : 1 ≤ log y := by linarith
  have q := zero_lt_one.trans_le l
  let S := ∑ n ∈ Icc 1 ⌊(y:ℝ)^θ⌋₊, E y n
  have bd : S / y ≤ C/(log y)^(k+1) := by
    have v := bv y hy
    rw [Real.rpow_natCast] at v
    rw [div_le_iff₀ yp,div_mul_eq_mul_div]
    exact v
  have absorb : (log X)^k ≤ (2:ℝ)^k * (log y)^(k+1) := by
    refine (pow_le_pow_left₀ lp.le ly k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l (by omega)) (by positivity)
  have loss : (log X)^k * (S/y) ≤ C*2^k := by
    refine (mul_le_mul_of_nonneg_left bd (pow_nonneg lp.le k)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right absorb cp.le]
  have sq : (|z|/X*(log X)^a)^2 ≤ 1+C*2^k := by
    rw [mul_pow,← pow_mul,mul_comm a 2]
    refine (mul_le_mul_of_nonneg_right ineq (by positivity)).trans ?_
    rw [add_mul,one_div,inv_mul_cancel₀ (by positivity),mul_right_comm,← pow_add]
    exact add_le_add le_rfl loss
  have v := (Real.le_sqrt (by positivity) (by positivity)).mpr sq
  rw [div_mul_eq_mul_div,div_le_iff₀ xp] at v
  exact (le_div_iff₀ (by positivity)).mpr v

theorem small_bv_range {α t : ℝ} (h : 0<α) (hu : α<1/10) (ht : 0<t) (F : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x^(1-α/2)≤y → y≤x →
      x^α*x^(1/2-2*α-t)*F ≤ y^(1/2-α/2) ∧ log x ≤ 2*log y := by
  let u := α+(1/2-2*α-t)
  let v := (1-α/2)*(1/2-α/2)
  have gap : 0 < v-u := by unfold v u; nlinarith [sq_nonneg α]
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop gap).eventually_ge_atTop F]
    with x hx hF
  intro y low _
  have xp := zero_lt_one.trans hx
  constructor
  · rw [← Real.rpow_add xp]
    calc
      _ ≤ x^u*x^(v-u) := mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg xp.le _)
      _ = (x^(1-α/2))^(1/2-α/2) := by
        rw [← Real.rpow_add xp,add_sub_cancel,← Real.rpow_mul xp.le]
      _ ≤ y^(1/2-α/2) := Real.rpow_le_rpow (by positivity) low (by linarith)
  have a := Real.log_le_log (by positivity) low
  rw [Real.log_rpow xp] at a
  nlinarith only [a,mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2≤1-α/2 by linarith) (log_pos hx).le]

end
end Erdos287.Scheme15Spectral
