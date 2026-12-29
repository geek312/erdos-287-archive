import verification.entropy.Scheme13PrimeBudget
import Erdos287.Scheme13SecondEntropy

/-! Close the recurrence without a constant loss at each logarithmic level.
The factor gain absorbs the additive constants in the prime budget. -/
namespace Erdos287.Scheme13EntropyInduction
open Real Finset Scheme13PrimeBudget Scheme13IteratedScale
open Scheme13PrimeFibres Scheme13SecondEntropy Scheme13LogCharge Scheme11Entropy
noncomputable section
set_option maxHeartbeats 1400000
variable {t j : ℕ} {w : ℝ}

def Bound (t : ℕ) := (1+log t)*entropy t ≤ 2^20*t*budget (third t)

theorem log128 : log 128 ≤ 5 := by
  rw [show (128:ℝ)=2^7 by norm_num,log_pow]
  push_cast
  linarith [log_two_lt_d9]

theorem reserve (h : 128 ≤ w) :
    16+2^20*(w+7)*budget (log w) ≤ 2^20*budget w := by
  have pos : 0 < w := by linarith
  have e := log_le_sub_one_of_pos (show (0:ℝ) < w/128 by positivity)
  rw [log_div pos.ne' (by norm_num)] at e
  have u : max 2 (log w) ≤ w/9 := max_le (by linarith) (by linarith [log128])
  have b : 9 ≤ (w+7) / max 2 (log w) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have c : (w+7)*gain (log w) ≤ w-2 := by
    rw [gain,mul_sub,mul_one,mul_one_div]
    linarith
  have a : w*gain w = w-1 := by
    rw [gain,max_eq_right (show 2 ≤ w by linarith),mul_sub,mul_one,mul_one_div,div_self pos.ne']
  rw [budget,budget,expand (show 1 < w by linarith)]
  linarith only [mul_le_mul_of_nonneg_right c (zero_le_one.trans (ge (log w))),
    congrArg (fun x => x*scale (log w)) a,ge (log w)]

theorem tiny (h : log t ≤ 3) : Bound t := by
  unfold Bound
  have x := log_natCast_nonneg t
  have z := mul_le_mul_of_nonneg_left (trivial_bound t) (show 0 ≤ 1+log t by linarith)
  linarith only [z,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left (budget_half (third t)) (Nat.cast_nonneg (α:=ℝ) t),
    Nat.cast_nonneg (α:=ℝ) t]

theorem base (ht : 1 < t) (hl : 1 ≤ log t) (hy : 1 ≤ log (log t))
    (h : log (log (log t)) ≤ 128) : Bound t := by
  let w := third t
  have eq : w = log (log (log t)) := triple (by exact_mod_cast ht.le) hl hy
  have l : 1 ≤ max 1 w := le_max_left _ _
  have up : max 1 w ≤ 128 := max_le (by norm_num) (by rw [eq];exact h)
  have u := entropy_three ht hl hy l (by rw [← eq]; exact le_max_right _ _)
    (by norm_num : (1:ℝ) ≤ 5) ((log_le_log (by linarith) up).trans log128)
  have f : max 1 w ≤ 2*budget w := by
    have q : max 1 w ≤ scale w := max_le (ge _) (dominates _)
    unfold budget
    linarith only [q,mul_le_mul_of_nonneg_left (gain_half w) (zero_le_one.trans (ge w))]
  have ln : 0 < log t := by linarith
  have y : (1+log t)*(t/log t:ℝ) ≤ 2*t := by
    rw [← mul_div_assoc,div_le_iff₀ ln]
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) t)]
  change (1+log t)*entropy t ≤ 2^20*t*budget w
  have z := mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ 1+log t)
  linarith only [z,mul_le_mul_of_nonneg_right y (zero_le_one.trans l),
    mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) t),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (zero_le_one.trans l)]

theorem inner (hl : 1 ≤ log t) (hy : 1 ≤ log (log t))
    (h : 128 ≤ log (log (log t))) (a : j ≤ ⌊log t⌋₊) (ih : Bound j) :
    entropy j ≤ 2^20*budget (log (log (log (log t)))) * ((j:ℝ)*cost j) := by
  have b := (Nat.cast_le (α:=ℝ)).mpr a |>.trans (Nat.floor_le (zero_le_one.trans hl))
  have x := budget_mono (third_mono b)
  rw [triple hl hy (by linarith)] at x
  have e := (show (1+log j)*entropy j ≤ _ from ih).trans
    (mul_le_mul_of_nonneg_left x (by positivity))
  rw [cost,mul_one_div,← mul_div_assoc,le_div_iff₀ (by linarith [log_natCast_nonneg j])]
  linarith only [e]

theorem all (t : ℕ) : Bound t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases sm : log t ≤ 3
    · exact tiny sm
    have ht : 1 < t := by
      by_contra! b
      interval_cases t <;> norm_num at sm
    have lp : 0 < log t := by linarith
    have hl : 1 ≤ log t := by linarith
    have hy : 1 ≤ log (log t) := (le_log_iff_exp_le lp).mpr (by linarith [exp_one_lt_d9])
    by_cases hw : log (log (log t)) ≤ 128
    · exact base ht hl hy hw
    let w := log (log (log t))
    have high : 128 ≤ w := by exact (lt_of_not_ge hw).le
    have z (p : ℕ) (hp : p ∈ large t 1) :
        entropy (t/p) ≤ 2^20*budget (log w) * (((t/p:ℕ):ℝ)*cost (t/p)) := by
      have pr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      exact inner hl hy high (cap ht hp).2 (ih _ (Nat.div_lt_self (by omega) pr.one_lt))
    have s := sum_le_sum z
    rw [← mul_sum] at s
    have tp := Nat.cast_nonneg (α:=ℝ) t
    have bp : 0 ≤ 2^20 * budget (log w) := by linarith only [budget_half (log w)]
    have e := mul_le_mul_of_nonneg_left ((log_split ht).trans (add_le_add le_rfl s))
      (show 0 ≤ 1+log t by linarith)
    have a : (1+log t) * ((t:ℝ)/log t) ≤ 2*t := by
      rw [← mul_div_assoc,div_le_iff₀ lp]
      linarith only [mul_le_mul_of_nonneg_right hl tp]
    have c := mul_le_mul_of_nonneg_left (sharp ht hl hy high) bp
    have b := mul_le_mul_of_nonneg_left (reserve high) tp
    unfold Bound
    rw [triple (by exact_mod_cast ht.le) hl hy]
    dsimp [w] at e c b
    linarith only [a,b,c,e]

theorem upper (t : ℕ) :
    entropy t ≤ (2:ℝ)^20*t/(1+log t) * scale (third t) := by
  have z : budget (third t) ≤ scale (third t) := by
    rw [budget]
    refine mul_le_of_le_one_right (zero_le_one.trans (ge _)) ?_
    unfold gain
    exact sub_le_self _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith [log_natCast_nonneg t]),mul_comm (entropy t)]
  exact (all t).trans (mul_le_mul_of_nonneg_left z (by positivity))

end
end Erdos287.Scheme13EntropyInduction
