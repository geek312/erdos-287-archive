import Mathlib

namespace Erdos287GapTheory.AffineSieve
open Finset

theorem shifted_square_tail (d m : ℕ) (hd : 0<d) :
    (∑ j ∈ range m, 1/((d:ℝ)+j+1)^2) ≤ 1/(d:ℝ)-1/((d:ℝ)+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    let u : ℝ := d+m
    have hu : 0<u := by dsimp [u]; positivity
    have hh : 1/(u+1)^2 ≤ 1/u-1/(u+1) := by
      field_simp
      nlinarith
    change _ + 1/(u+1)^2 ≤ 1/(d:ℝ)-1/((d:ℝ)+(m+1))
    rw [← add_assoc]
    change _ ≤ 1/(d:ℝ)-1/(u+1)
    change _ ≤ 1/(d:ℝ)-1/u at ih
    linarith

/-- A finite Euler-product error. The index j represents p=d+2+j.
The bound permits any subset of good primes, uniformly in its upper end. -/
theorem bad_prime_product {d m : ℕ} (hd : 0<d) {S : Finset ℕ} (hs : S ⊆ range m)
    {C : ℝ} (hC : 0 ≤ C) :
    (∏ j ∈ S, (1+C/((d:ℝ)+j+1)^2))-1 ≤ C*Real.exp C / d := by
  let f := fun j : ℕ => C/((d:ℝ)+j+1)^2
  have hpos (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hA : 0≤∑ j ∈ S, f j := sum_nonneg fun j _ => hpos j
  have ht := shifted_square_tail d m hd
  have hS : (∑ j ∈ S, 1/((d:ℝ)+j+1)^2) ≤ 1/(d:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)).trans
      (ht.trans (sub_le_self _ (by positivity)))
  have hnorm : (∑ j ∈ S, f j) ≤ C/d := by
    calc
      _ = C*∑ j ∈ S, 1/((d:ℝ)+j+1)^2 := by simp [f,Finset.mul_sum,div_eq_mul_inv]
      _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hS hC
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hB := hnorm.trans (div_le_self hC hD)
  let a := ∑ j ∈ S, f j
  have major : (∏ j ∈ S, (1+f j)) ≤ Real.exp a := by
    rw [show Real.exp a = ∏ j ∈ S, Real.exp (f j) by simp [a,Real.exp_sum]]
    exact prod_le_prod (fun j _ => by linarith [hpos j])
      (fun j _ => by linarith [Real.add_one_le_exp (f j)])
  have htang := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at htang
  have hh : a*Real.exp a ≤ (C/d)*Real.exp C :=
    mul_le_mul hnorm (Real.exp_le_exp.mpr hB) (Real.exp_pos a).le (by positivity)
  change (∏ j ∈ S, (1+f j))-1 ≤ _
  calc
    _ ≤ a*Real.exp a := by nlinarith [major]
    _ ≤ _ := hh.trans_eq (by ring)

end Erdos287GapTheory.AffineSieve
