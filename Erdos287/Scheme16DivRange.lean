import Erdos287.Scheme16DivProgression

/-! Divisor moments in real-power ranges. The upper bound for the number
of terms follows from the two endpoints, including progressions crossing zero. -/
namespace Erdos287.Scheme16Div
open Finset Real
set_option maxHeartbeats 750000

theorem size {x C : ℝ} {J : ℕ} {a d : ℤ} (hx : 1 ≤ x) (hc : 0 ≤ C)
    (hd : d ≠ 0) (hj : 0 < J)
    (hs : ∀ i ∈ range J, ((a+d*(i:ℕ)).natAbs:ℝ) ≤ x^C) :
    1 + log J ≤ (3+C)*(1+log x) := by
  have h0 : (a.natAbs : ℝ) ≤ x^C := by simpa using hs 0 (mem_range.mpr hj)
  have h1 := hs (J-1) (mem_range.mpr (by omega))
  have tail : J-1 ≤ (a+d*((J-1:ℕ):ℤ)).natAbs + a.natAbs := by
    apply le_trans _ (Int.natAbs_sub_le _ _)
    rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)
  have j : (J:ℝ) ≤ 3*x^C := by
    have t : ((J-1:ℕ):ℝ) ≤ (a+d*((J-1:ℕ):ℤ)).natAbs + (a.natAbs:ℝ) := by
      exact_mod_cast tail
    rw [Nat.cast_sub hj,Nat.cast_one] at t
    linarith [one_le_rpow hx hc]
  have xp : 0 < x := zero_lt_one.trans_le hx
  have e := log_le_log (by positivity) j
  rw [log_mul (by norm_num) (by positivity),log_rpow xp] at e
  linarith [log_nonneg hx, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

/-- The logarithmic loss depends only on the moment and the ratio C/ε. -/
theorem range_moment (k : ℕ) {x C ε : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ C) (he : 0 < ε)
    {J : ℕ} (hj : x^ε ≤ (J:ℝ)) (a d : ℤ) (hd : d ≠ 0)
    (hs : ∀ i ∈ range J, ((a+d*(i:ℕ)).natAbs:ℝ) ≤ x^C)
    (A : Finset ℕ) (hA : A ⊆ range J) (hz : ∀ i ∈ A, a+d*i ≠ 0) :
    let K := 2*⌈C/ε⌉₊*k
    ∑ i ∈ A, ((a+d*(i:ℕ)).natAbs.divisors.card:ℝ)^k ≤
      (2:ℝ)^(K+1) * J * (d.natAbs.divisors.card:ℝ)^(K+1) *
        ((3+C)*(1+log x))^(2^K : ℕ) := by
  let B := ⌈C/ε⌉₊
  have hu : 0 < (J:ℝ) := (rpow_pos_of_pos (zero_lt_one.trans_le hx) ε).trans_le hj
  have p : 0 < J := by exact_mod_cast hu
  have b : x^C ≤ (J:ℝ)^B := calc
    _ ≤ x^(ε*(B:ℝ)) := rpow_le_rpow_of_exponent_le hx
      ((div_le_iff₀' he).mp (Nat.le_ceil _))
    _ = (x^ε)^B := rpow_mul_natCast (by positivity) _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hj _
  have hb (i : ℕ) (hi : i ∈ A) : (a+d*i).natAbs ≠ 0 ∧ (a+d*i).natAbs ≤ J^B :=
    ⟨(Int.natAbs_pos.mpr (hz i hi)).ne', by exact_mod_cast (hs i (hA hi)).trans b⟩
  apply le_trans (progression k B J a d hd p A hA hb)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg (by exact_mod_cast p)))
      (size hx hc hd p hs) _) (by positivity)

end Erdos287.Scheme16Div

