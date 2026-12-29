import Erdos287.Scheme13PrimeFibres
import Erdos287.Scheme13LogCharge

/-! Iterated bounds for the number of distinct reciprocal sums.
They are uniform in both the multiplier and the maximum denominator. -/
namespace Erdos287.Scheme13SecondEntropy
open Finset Filter Real Scheme11Entropy Scheme9Paths Scheme13LogCharge Scheme13PrimeFibres
open scoped Classical
noncomputable section

variable {t j : ℕ} {W Z B : ℝ}

theorem inner (hj : 1 ≤ j) (hb : 8 ≤ B) (hh : 3 ≤ log j → entropy j * log j ≤ B*j) :
    entropy j ≤ 2*B*(∑ a ∈ Icc 1 j, cost a) := by
  have jp : 0 < (j:ℝ) := by positivity
  have bp : 0 < B := by linarith
  have s : 0 < 1 + log j := add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _)
  have low : (j:ℝ)/(1+log j) ≤ ∑ a ∈ Icc 1 j, cost a := by
    calc
      _ = ∑ _a ∈ Icc 1 j, cost j := by
        simp [cost,div_eq_mul_inv]
      _ ≤ _ := by
        refine sum_le_sum fun a ha => one_div_le_one_div_of_le
          (add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _)) ?_
        obtain ⟨lo,hi⟩ := mem_Icc.mp ha
        exact add_le_add_right (log_le_log (by positivity) (by exact_mod_cast hi)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ s]
  by_cases h : 3 ≤ log j
  · have u := hh h
    have up := mul_le_mul_of_nonneg_left (show 1 + log j ≤ 2*log j by linarith)
      (show 0 ≤ entropy j from log_nonneg (by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
          (by exact_mod_cast (size_pos j).ne' : (distinctSubsetSums j).card ≠ 0))))
    linarith only [u,up]
  · refine (mul_le_mul_of_nonneg_right (trivial_bound j) s.le).trans ?_
    rw [mul_comm _ (j:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) jp.le

theorem iterate (ht : 1 < t) (hl : 1 ≤ log t) (hz : 1 ≤ log (log t))
    (hw : 1 ≤ W) (hW : log (log (log t)) ≤ W) (hb : 8 ≤ B)
    (hh : ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ log t → 3 ≤ log j → entropy j * log j ≤ B*j) :
    entropy t ≤ 25 * (t/log t) * (B*W) := by
  have lp : 0 < log t := by linarith
  have wp : 0 < W := by linarith
  have tp : 0 < (t:ℝ) := by positivity
  have bp : 0 < B := by linarith
  have small (p : ℕ) (hp : p ∈ large t 1) :
      entropy (t/p) ≤ 2*B * (∑ a ∈ Icc 1 (t/p), cost a) := by
    obtain ⟨h₀,h₁⟩ := cap ht hp
    exact inner h₀ hb (hh _ h₀ ((Nat.cast_le.mpr h₁).trans (Nat.floor_le lp.le)))
  have sum := sum_le_sum small
  rw [← mul_sum] at sum
  have ub : 1 + log (1+log ⌊log t⌋₊) ≤ 3*W := by
    have e := Nat.floor_pos.mpr hl
    have n := log_le_log (show 0 < (⌊log t⌋₊:ℝ) by positivity) (Nat.floor_le lp.le)
    have h := log_le_log (add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg ⌊log t⌋₊))
      (show 1+log ⌊log t⌋₊ ≤ 2*log (log t) by linarith)
    rw [log_mul (by norm_num) (by linarith : log (log t) ≠ 0)] at h
    linarith [log_two_lt_d9]
  have v := (swapped ht).trans (mul_le_mul_of_nonneg_left ub (by positivity))
  have e := (log_split ht).trans (add_le_add le_rfl
    (sum.trans (mul_le_mul_of_nonneg_left v (by positivity))))
  exact e.trans (by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hb hw zero_le_one bp.le) (div_pos tp lp).le
    rw [mul_div_assoc]
    linarith only [h])

theorem entropy_two (ht : 1 < t) (hl : 1 ≤ log t) (hz : 1 ≤ log (log t))
    (hw : 1 ≤ W) (hW : log (log (log t)) ≤ W) :
    entropy t ≤ 400 * (t/log t) * W^2 := by
  have h (j : ℕ) (hj : 1 ≤ j) (a : (j:ℝ) ≤ log t) (h : 3 ≤ log j) :
      entropy j * log j ≤ 16*W*j := by
    have d := log_le_log (by positivity) a
    have h₁ : log (log j) ≤ W := (log_le_log (by linarith) d).trans hW
    have h₂ : 1 ≤ log (log j) := (le_log_iff_exp_le (by linarith)).mpr
      (by linarith [exp_one_lt_d9])
    have one : 1 < j := by
      by_contra! hn
      norm_num [le_antisymm hn hj] at h
    have lp : 0 < log j := by linarith
    have u := (le_div_iff₀ lp).mp (entropy_bound one (by linarith) h₂)
    exact u.trans (by rw [mul_right_comm 16 W]; gcongr)
  exact (iterate ht hl hz hw hW (by linarith : 8 ≤ 16*W) h).trans_eq (by ring)

theorem entropy_three (ht : 1 < t) (hl : 1 ≤ log t) (hu : 1 ≤ log (log t))
    (hw : 1 ≤ W) (hW : log (log (log t)) ≤ W) (hz : 1 ≤ Z) (hZ : log W ≤ Z) :
    entropy t ≤ 10000 * (t/log t) * (W*Z^2) := by
  have h (j : ℕ) (hj : 1 ≤ j) (a : (j:ℝ) ≤ log t) (h : 3 ≤ log j) :
      entropy j * log j ≤ 400*Z^2*j := by
    have d := log_le_log (by positivity) a
    have h₁ : log (log j) ≤ W := (log_le_log (by linarith) d).trans hW
    have h₂ : 1 ≤ log (log j) := (le_log_iff_exp_le (by linarith)).mpr
      (by linarith [exp_one_lt_d9])
    have one : 1 < j := by
      by_contra! hn
      norm_num [le_antisymm hn hj] at h
    have lp : 0 < log j := by linarith
    have u := entropy_two one (by linarith) h₂ hz
      ((log_le_log (by linarith) h₁).trans hZ)
    rw [← mul_div_assoc,div_mul_eq_mul_div] at u
    exact ((le_div_iff₀ lp).mp u).trans_eq (by ring)
  have h₀ : 8 ≤ 400*Z^2 := by linarith only [one_le_pow₀ hz (n:=2)]
  exact (iterate ht hl hu hw hW h₀ h).trans_eq (by ring)

theorem list_bound (ht : 1 < t) (hl : 1 ≤ log t) (hz : 1 ≤ log (log t))
    (hw : 1 ≤ W) (hW : log (log (log t)) ≤ W) (hZ₀ : 1 ≤ Z) (hZ : log W ≤ Z) (M : ℕ) :
    log ((entropyList M t).card:ℝ) ≤ 10100 * (t/log t) * (W*Z^2) := by
  have lp : 0 < log t := by linarith
  have wp : 0 < W := by linarith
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
  have big := lb.trans (le_mul_of_one_le_right (div_pos tp lp).le (one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ hZ₀ (n:=2))))
  have main := entropy_three ht hl hz hw hW hZ₀ hZ
  unfold entropy at main
  linarith only [hl,e,main,big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]


end
end Erdos287.Scheme13SecondEntropy
