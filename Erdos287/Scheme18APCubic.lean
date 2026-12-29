import Erdos287.Scheme15BandGrowth
import Erdos287.Scheme18APLoss

namespace Erdos287.Scheme18AP
open Finset Real Filter Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {m : ℕ} (R : Rows m)

theorem interior_gap {i j : ℕ} (hi : i+1 < m) (hj : j < m) (jp : 0 < j) :
    R.A ≤ R.h (i,j) ∧ R.B ≤ R.h (i,j) := by
  have pair (i j : ℕ) (a : i < m) (b : j < m) : (i,j) ∈ pairs m :=
    mem_product.mpr ⟨mem_range.mpr a,mem_range.mpr b⟩
  have a := R.gap _ (pair i j (by omega) hj)
  have b := R.gap _ (pair (i+1) j hi hj)
  have c := R.gap _ (pair i 0 (by omega) (by omega))
  simp only [Nat.mul_succ,Nat.mul_zero] at a b c
  have := Nat.mul_le_mul_left R.B (show 1 ≤ j from jp)
  simp only [Nat.mul_one] at this
  omega

theorem lower_product (hm : 1 ≤ m) :
    log (R.h (0,0)) + ((m:ℝ)-1)^2*(log ((R.A*R.B:ℕ):ℝ)/2) ≤
      ∑ z ∈ pairs m, log (R.h z) := by
  let S := range (m-1) ×ˢ Ico 1 m
  have sub : insert (0,0) S ⊆ pairs m := by
    intro z hz
    rcases mem_insert.mp hz with rfl|u
    · exact mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hm⟩
    obtain ⟨l,r⟩ := mem_product.mp u
    exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp l).trans_le (Nat.sub_le _ _)),
      mem_range.mpr (mem_Ico.mp r).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun z hz _ => log_nonneg (show (1:ℝ) ≤ R.h z by exact_mod_cast R.pos z hz)))
  rw [sum_insert (by simp [S])]
  apply add_le_add le_rfl
  have ca : (S.card:ℝ) = ((m:ℝ)-1)^2 := by
    simp only [S,card_product,card_range,Nat.card_Ico,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,sq]
  rw [←ca,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨i,j⟩ h
  obtain ⟨l,r⟩ := mem_product.mp h
  have il := mem_range.mp l
  obtain ⟨a,b⟩ := interior_gap R (i:=i) (j:=j) (by omega) (mem_Ico.mp r).2 (mem_Ico.mp r).1
  have ap : (0:ℝ) < R.A := Nat.cast_pos.mpr R.a
  have bp : (0:ℝ) < R.B := Nat.cast_pos.mpr R.b
  rw [Nat.cast_mul,log_mul ap.ne' bp.ne']
  linarith [log_le_log ap (Nat.cast_le.mpr a),log_le_log bp (Nat.cast_le.mpr b)]

theorem gap_to_multiplier (hm : 1 ≤ m) {L : ℕ} (pos : 0 < L)
    (common : ∀ z ∈ pairs m, R.h z ∣ L) :
    log (R.h (0,0)) + (((m:ℝ)-1)^2/2-2*m)*log ((R.A*R.B:ℕ):ℝ) ≤ log L +
       (m:ℝ)^2*(3*log m+(log m)^2) := by
  have loss := (lower_product R hm).trans (total_cost R hm pos common)
  have mp : 0 < m := hm
  have fac : log (m.factorial:ℝ) ≤ (m:ℝ)*log m := by
    have aux := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (Nat.cast_le.mpr (Nat.factorial_le_pow m))
    rwa [Nat.cast_pow,Real.log_pow] at aux
  rw [repeatedBudget,Nat.cast_mul (R.A*R.B) m.factorial,log_mul (Nat.cast_ne_zero.mpr (Nat.mul_pos R.a R.b).ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')] at loss
  linarith only [loss,mul_le_mul_of_nonneg_left fac (Nat.cast_nonneg (α:=ℝ) m)]

theorem elementary_scale :
    ∀ᶠ m : ℕ in atTop, 100 ≤ m ∧ (m:ℝ)/2 ≤ Chebyshev.theta m ∧
      3*log m+(log m)^2 ≤ (m:ℝ)/100 := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 100,
    t.eventually (Scheme15Band.log_powers_small 1 100 (1/2) (by norm_num) (by norm_num))]
    with m hm hg
  have h : (100:ℝ) ≤ m := by exact_mod_cast hm
  have p : (1:ℝ) ≤ m := by linarith
  change 100 * (log m)^1 ≤ (m:ℝ)^(1/2:ℝ) at hg
  rw [pow_one,←sqrt_eq_rpow] at hg
  have s := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  have sp := sqrt_nonneg (m:ℝ)
  have sm : √(m:ℝ) ≤ m := by nlinarith
  have lp := log_nonneg p
  have e : log (m+1:ℝ) ≤ log 2+log m := by
    rw [←log_mul (by norm_num) (by linarith)]
    exact log_le_log (by positivity) (by linarith)
  refine ⟨hm,le_trans ?_ (Chebyshev.theta_ge m),?_⟩
  · nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  · nlinarith [mul_le_mul_of_nonneg_left hg lp,mul_le_mul_of_nonneg_left hg sp]

theorem cubic_AP :
    ∀ᶠ m : ℕ in atTop, ∀ R : Rows m, ∀ L : ℕ, 0 < L →
    (∀ z ∈ pairs m, R.h z ∣ L) →
    log (R.h (0,0)) + (m:ℝ)^3/10 ≤ log L := by
  filter_upwards [elementary_scale] with m data
  obtain ⟨hm,a,b⟩ := data
  intro R L pos common
  have h : (100:ℝ) ≤ m := by exact_mod_cast hm
  have coeff : (m:ℝ)^2/4 ≤ ((m:ℝ)-1)^2/2-2*m := by nlinarith
  have x := a.trans (step_lower R)
  have u := mul_le_mul coeff x (by positivity)
    (le_trans (by positivity) coeff)
  have v := mul_le_mul_of_nonneg_left b (sq_nonneg (m:ℝ))
  linarith only [u,v,gap_to_multiplier R (by omega) pos common,
    show 0 ≤ (m:ℝ)^3 by positivity]

end
end Erdos287.Scheme18AP

