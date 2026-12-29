import verification.entropy.Scheme13FactorialCharge
import Erdos287.Scheme13LogCharge

/-! Abel summation on integer cofactors, without a prime counting estimate. -/
namespace Erdos287.Scheme13AbelCharge
open Finset Real Scheme13FactorialCharge Scheme13LogCharge
noncomputable section
set_option maxHeartbeats 1100000
variable {P : Finset ℕ} {t n : ℕ}

def mass (t p : ℕ) := ((t/p:ℕ):ℝ)*log p
def prefixSet (P : Finset ℕ) (t k : ℕ) := P.filter (fun p => t/p ≤ k)
def credit (P : Finset ℕ) (t k : ℕ) :=
  ∑ p ∈ prefixSet P t k, mass t p * (cost (t/p)-cost k)

theorem difference (P : Finset ℕ) (t k : ℕ) :
    credit P t (k+1) = credit P t k +
      (∑ p ∈ prefixSet P t k, mass t p) * (cost k-cost (k+1)) := by
  unfold credit
  rw [sum_mul,← sum_add_distrib]
  have e : prefixSet P t k ⊆ prefixSet P t (k+1) :=
    fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,Nat.le_succ_of_le (mem_filter.mp hp).2⟩
  rw [← sum_subset e (f:=fun p => mass t p * (cost (t/p)-cost (k+1))) (by
    intro p hp h
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have c : ¬ t/p ≤ k := fun v => h (mem_filter.mpr ⟨a,v⟩)
    rw [show t/p = k+1 by omega,sub_self,mul_zero])]
  exact sum_congr rfl fun _ _ => by ring

theorem credit_bound (ht : 0 < t) (hn : 1 ≤ n)
    (pr : ∀ p ∈ P, Nat.Prime p) (lo : ∀ p ∈ P, 1 ≤ t/p) :
    credit P t n + t * (4 + log n) * cost n ≤ (t:ℝ)*(4+log (1+log n)) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have z : credit P t 1 = 0 := by
      refine sum_eq_zero fun p hp => ?_
      obtain ⟨v,b⟩ := mem_filter.mp hp
      rw [le_antisymm b (lo p v),sub_self,mul_zero]
    simp [z,cost]
  | succ n hn ih =>
    have np : 0 < (n:ℝ) := by positivity
    have up : 0 < 1+log n := by linarith [log_natCast_nonneg n]
    have vp : 0 < 1+log (↑(n+1):ℝ) := by linarith [log_natCast_nonneg (n+1)]
    have mono : log (n:ℝ) ≤ log (↑(n+1):ℝ) :=
      log_le_log np (by exact_mod_cast Nat.le_succ n)
    have ch : 0 ≤ cost n - cost (n+1) := sub_nonneg.mpr
      (one_div_le_one_div_of_le up (add_le_add_right mono 1))
    have prior : (∑ p ∈ prefixSet P t n, mass t p) ≤ (t:ℝ)*(4+log n) :=
      prefix_cost ht hn (fun p hp => pr p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    have z := step up vp
    rw [sub_eq_add_neg] at z
    have charge : (log (↑(n+1):ℝ) - log n)*cost (n+1) ≤
        log (1+log (↑(n+1):ℝ))-log (1+log n) := by
      rw [cost,mul_one_div]
      exact (congrArg (· / (1+log (↑(n+1):ℝ)))
        (show log (↑(n+1):ℝ) - log n = (1+log (↑(n+1):ℝ)) + -(1+log n) by ring)).le.trans z
    rw [difference]
    linarith only [ih,mul_le_mul_of_nonneg_right prior ch,
      mul_le_mul_of_nonneg_left charge (Nat.cast_nonneg (α:=ℝ) t)]

theorem abel (ht : 0 < t) (hn : 1 ≤ n)
    (pr : ∀ p ∈ P, Nat.Prime p) (range' : ∀ p ∈ P, 1 ≤ t/p ∧ t/p ≤ n) :
    (∑ p ∈ P, mass t p * cost (t/p)) ≤ (t:ℝ)*(4+log (1+log n)) := by
  have f : prefixSet P t n=P := filter_true_of_mem (fun p hp => (range' p hp).2)
  have v := credit_bound ht hn pr (fun p hp => (range' p hp).1)
  have d := mul_le_mul_of_nonneg_right
    (prefix_cost ht hn pr (fun p hp => (range' p hp).2)) (positive n).le
  change (∑ p ∈ P, mass t p) * cost n ≤ _ at d
  unfold credit at v
  rw [f] at v
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at v
  linarith only [v,d]

end
end Erdos287.Scheme13AbelCharge
