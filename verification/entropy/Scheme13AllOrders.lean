import verification.entropy.Scheme13EntropyInduction
import verification.entropy.Scheme13ScaleRatio

/-! The product has only finitely many active factors. The same upper
estimate controls the list of possible large prime divisors. -/
namespace Erdos287.Scheme13AllOrders
open Real Finset Scheme13IteratedScale Scheme13ScaleRatio
open Scheme13PrimeFibres Scheme13EntropyInduction Scheme9Paths Scheme11Entropy
noncomputable section
set_option maxHeartbeats 1000000
variable {v : ℝ} {t n : ℕ}

theorem recursion (x : ℝ) : scale x = max 1 x * scale (ell x) := by
  by_cases h : 1 < x
  · rw [max_eq_right h.le,uncapped h.le,expand h]
  have e := le_of_not_gt h
  rw [small e,ell,max_eq_left e,log_one,small zero_le_one,one_mul]

theorem finite_product (h : ⌈v⌉₊ ≤ n) :
    scale v = ∏ i ∈ range n, max 1 (ell^[i] v) := by
  induction n generalizing v with
  | zero =>
    have q : v ≤ (0:ℝ) := by simpa using (Nat.ceil_le.mp h : v ≤ ((0:ℕ):ℝ))
    rw [small (q.trans zero_le_one),range_zero,prod_empty]
  | succ n ih =>
    have g : ⌈ell v⌉₊ ≤ n := by
      by_cases p : 1 < v
      · rw [uncapped p.le]
        have a := shrink p
        omega
      · rw [ell,max_eq_left (le_of_not_gt p),log_one]
        simp
    rw [recursion v,ih g,prod_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    rw [mul_comm]

theorem log_scale (h : ⌈v⌉₊ ≤ n) :
    log (scale v) = ∑ i ∈ range n, ell^[i+1] v := by
  rw [finite_product h,log_prod (fun i _ => by positivity)]
  exact sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply']; rfl

theorem upper (t : ℕ) (h : ⌈third t⌉₊ ≤ n) :
    log ((Scheme11Entropy.distinctSubsetSums t).card:ℝ) ≤
      2^20*t/(1+log t)*∏ i ∈ range n, max 1 (ell^[i] (third t)) := by
  rw [← finite_product h]
  exact Scheme13EntropyInduction.upper t

theorem list_bound (ht : 1 < t) (hl : 1 ≤ log t) (M : ℕ) :
    log ((entropyList M t).card:ℝ) ≤ 1048676 * (t/log t) * scale (third t) := by
  have lp : 0 < log t := by linarith
  have sp := zero_lt_one.trans_le (ge (third t))
  have tp : 0 < (t:ℝ) := by positivity
  by_cases hs : (entropyList M t).card = 0
  · rw [hs,Nat.cast_zero,log_zero]; positivity
  have pos : 0 < (entropyList M t).card := Nat.pos_of_ne_zero hs
  have e := log_le_log (Nat.cast_pos.mpr pos : 0 < ((entropyList M t).card:ℝ))
    (Nat.cast_le.mpr (entropyList_card_bound M t))
  push_cast at e
  rw [log_mul (size_pos t).ne' (by positivity),log_mul (by norm_num) tp.ne'] at e
  have root : log t ≤ √(t:ℝ) := by
    have sq := sqrt_pos_of_pos tp
    have u := log_le_sub_one_of_pos (show 0 < √(t:ℝ)/2 by positivity)
    rw [log_div sq.ne' (by norm_num),log_sqrt tp.le] at u
    linarith [log_two_lt_d9]
  have lb : log t ≤ t/log t :=
    (le_div_iff₀ lp).mpr ((mul_self_le_mul_self lp.le root).trans (mul_self_sqrt tp.le).le)
  have big := lb.trans (le_mul_of_one_le_right (div_pos tp lp).le (ge (third t)))
  have a := Scheme13EntropyInduction.upper t
  have b : (2:ℝ)^20*t/(1+log t)*scale (third t) ≤
      (2:ℝ)^20*(t/log t)*scale (third t) := by
    rw [← mul_div_assoc]
    gcongr
    linarith
  have main := a.trans b
  unfold entropy at main
  linarith only [hl,e,main,big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end
end Erdos287.Scheme13AllOrders
