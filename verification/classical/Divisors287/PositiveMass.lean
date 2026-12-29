import Erdos287.Moments

/-! Quantitative form of the grouped second moment. No sieve hypothesis
is used in this module. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 900000
variable {ι : Type*} {t : Finset ι} {w : ι → ℝ} {X : ι → Fin 145 → ℝ}

def useful (t : Finset ι) (X : ι → Fin 145 → ℝ) :=
  t.filter (fun n => 40 ≤ (hitGroups (X n)).card)

theorem hit_cauchy (hw : ∀ i ∈ t, 0 ≤ w i) (hx : ∀ i ∈ t, ∀ g, 0 ≤ X i g) :
    groupFirstMoment t w X ^ 2 ≤
      (∑ i ∈ t, w i * ((hitGroups (X i)).card:ℝ)) * groupSecondMoment t w X := by
  unfold groupFirstMoment groupSecondMoment
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i hi => mul_nonneg (hw i hi) (Nat.cast_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (group_sum_sq_le_hits_mul_second (X i) (hx i hi))
    (sq_nonneg (w i))]

theorem hit_mass (hw : ∀ i ∈ t, 0 ≤ w i) :
    (∑ i ∈ t, w i * ((hitGroups (X i)).card:ℝ)) ≤
       39*(∑ i ∈ t, w i)+106*(∑ i ∈ useful t X, w i) := by
  rw [useful,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have c : (hitGroups (X i)).card ≤ 145 := by
    simpa using (card_le_univ (hitGroups (X i)))
  split
  · have z : ((hitGroups (X i)).card:ℝ) ≤ 145 := by exact_mod_cast c
    linarith only [mul_le_mul_of_nonneg_left z (hw i hi)]
  · rename_i small
    have z : ((hitGroups (X i)).card:ℝ) ≤ 39 := by exact_mod_cast (show _ ≤ 39 by omega)
    linarith only [mul_le_mul_of_nonneg_left z (hw i hi)]

theorem many (hw : ∀ i ∈ t, 0 ≤ w i) (hx : ∀ i ∈ t, ∀ g, 0 ≤ X i g)
    (hp : 0 < groupFirstMoment t w X)
    (h : 145 * (∑ i ∈ t, w i) * groupSecondMoment t w X /
       groupFirstMoment t w X ^ 2 ≤ 37163 / 10000) :
    (∑ i ∈ t, w i) ≤ 10000*(∑ i ∈ useful t X, w i) := by
  have cs := hit_cauchy hw hx
  have hp2 := sq_pos_of_pos hp
  have dq : 0 < groupSecondMoment t w X := by
    by_contra! e
    have n := sum_nonneg (s:=t) fun i hi =>
      mul_nonneg (hw i hi) (Nat.cast_nonneg (α:=ℝ) (hitGroups (X i)).card)
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos n e)) (hp2.trans_le cs)
  have z := hit_mass (X:=X) hw
  have b := (div_le_iff₀ hp2).mp h
  have p := sum_nonneg hw
  apply le_of_mul_le_mul_right _ dq
  linarith only [b,cs,mul_le_mul_of_nonneg_right z dq.le,mul_nonneg p dq.le]

theorem abundance (hw : ∀ i ∈ t, 0 ≤ w i) (hx : ∀ i ∈ t, ∀ g, 0 ≤ X i g)
    (hp : 0 < groupFirstMoment t w X)
    (h : 145 * (∑ i ∈ t, w i) * groupSecondMoment t w X /
       groupFirstMoment t w X ^ 2 ≤ 37163 / 10000) :
    (∑ i ∈ t, w i)^2 ≤ 10^8 * ((useful t X).card:ℝ) * ∑ i ∈ t, (w i)^2 := by
  have a := pow_le_pow_left₀ (sum_nonneg hw) (many hw hx hp h) 2
  have b : (∑ i ∈ useful t X, w i)^2 ≤
      ((useful t X).card:ℝ) * ∑ i ∈ useful t X, w i ^ 2 := by
    simpa using weighted_sum_sq_le (useful t X) (fun _ => 1) w (by intros; norm_num)
  have c := sum_le_sum_of_subset_of_nonneg (show useful t X ⊆ t from filter_subset _ _)
    (fun i _ _ => sq_nonneg (w i))
  linarith only [a,b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (useful t X).card)]

end
end Erdos287.Denominator

