import Mathlib

/-! A prefix estimate for the weights floor(t/p) log p.
It uses factorial divisibility and the exponential series only. -/
namespace Erdos287.Scheme13FactorialCharge
open Real Finset
noncomputable section
set_option maxHeartbeats 800000
variable {P : Finset ℕ} {t r n k : ℕ}

theorem blocks (h : r*n ≤ t) : (n.factorial)^r ∣ t.factorial := by
  have u : (n.factorial)^r ∣ (r*n).factorial := by
    simpa using Nat.prod_factorial_dvd_factorial_sum (range r) (fun _ => n)
  exact u.trans (Nat.factorial_dvd_factorial h)

theorem packet (t : ℕ) (h : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, p^(t/p)) ∣ t.factorial := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp]
    have prime := h p (mem_insert_self _ _)
    have others : ∀ q ∈ P, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    have c : (p^(t/p)).Coprime (∏ q ∈ P, q^(t/q)) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact Nat.coprime_pow_primes _ _ prime (others q hq) (by rintro rfl; contradiction)
    exact c.mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow_of_dvd (Nat.dvd_factorial prime.pos le_rfl) _).trans
        (blocks (Nat.div_mul_le_self t p))) (ih others)

theorem combined (h : ∀ p ∈ P, Nat.Prime p) (u : ∀ p ∈ P, n < p) (b : r*n ≤ t) :
    (∏ p ∈ P, p^(t/p)) * n.factorial^r ∣ t.factorial := by
  have c : Nat.Coprime (∏ p ∈ P, p^(t/p)) (n.factorial^r) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
    exact (((h p hp).coprime_factorial_of_lt (u p hp)).pow_left _).pow_right _
  exact c.mul_dvd_of_dvd_of_dvd (packet t h) (blocks b)

theorem lower (hn : 0 < n) :
    (n:ℝ)*log n - n ≤ log n.factorial := by
  have h := log_le_log (by positivity : (0:ℝ) < (n:ℝ)^n / n.factorial)
    (pow_div_factorial_le_exp (n:ℝ) (by positivity) n)
  rw [log_div (by positivity) (by positivity),log_pow,log_exp] at h
  linarith

theorem estimate (h : ∀ p ∈ P, Nat.Prime p)
    (u : ∀ p ∈ P, n < p) (b : r*n ≤ t) :
    (∑ p ∈ P, ((t/p:ℕ):ℝ)*log p) + r * log n.factorial ≤ (t:ℝ)*log t := by
  have e := (Nat.le_of_dvd (Nat.factorial_pos t) (combined h u b)).trans
    (Nat.factorial_le_pow t)
  have po (p : ℕ) (hp : p ∈ P) : 0 < (p:ℝ) := by exact_mod_cast (h p hp).pos
  have px : 0 < ∏ p ∈ P, (p:ℝ)^(t/p) := prod_pos fun p hp => pow_pos (po p hp) _
  have e' : (∏ p ∈ P, (p:ℝ)^(t/p)) * (n.factorial:ℝ)^r ≤ (t:ℝ)^t := by exact_mod_cast e
  have v := log_le_log (by positivity) e'
  rw [log_mul px.ne' (by positivity),log_prod (fun p hp => (pow_pos (po p hp) _).ne')] at v
  simp only [log_pow] at v
  exact v

theorem split_cost {t n r k : ℝ} (ht : 0 < t) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hr : r = k+1) (h₁ : r*n ≤ t) (h₂ : t < r*(n+1)) :
    t*log t - r*(n*log n-n) ≤ t*(4+log k) := by
  have rp : 0 ≤ r := by linarith
  have np : 0 < n := by linarith
  have kp : 0 < k := by linarith
  have bound : t ≤ 4*k*n := by
    refine h₂.le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hn rp, mul_le_mul_of_nonneg_right hk np.le]
  have w := log_le_log ht bound
  rw [log_mul (by positivity) np.ne',log_mul (by norm_num) kp.ne',
    show (4:ℝ) = 2^2 from by norm_num,log_pow] at w
  have c : log t ≤ 2 + log k + log n := by push_cast at w; linarith [log_two_lt_d9]
  have loss : (t-r*n)*log n ≤ t := calc
    _ ≤ r*n := mul_le_mul (by linarith) (by linarith [log_le_sub_one_of_pos np])
      (log_nonneg hn) rp
    _ ≤ t := h₁
  linarith only [loss,h₁,mul_le_mul_of_nonneg_left c ht.le]

theorem prefix_cost (ht : 0 < t) (hk : 1 ≤ k)
    (h : ∀ p ∈ P, Nat.Prime p) (u : ∀ p ∈ P, t/p ≤ k) :
    (∑ p ∈ P, ((t/p:ℕ):ℝ)*log p) ≤ (t:ℝ)*(4+log k) := by
  let r := k+1
  let n := t/r
  have high (p : ℕ) (hp : p ∈ P) : n < p := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (h p hp).pos).mp (Nat.lt_succ_of_le (u p hp))
  have b : r*n ≤ t := Nat.mul_div_le t r
  have a := estimate h high b
  have tp : 0 < (t:ℝ) := by positivity
  by_cases hn : n = 0
  · simp only [hn,Nat.factorial_zero,Nat.cast_one,log_one,mul_zero,add_zero] at a
    have l : t ≤ k := Nat.le_of_lt_succ (Nat.div_eq_zero_iff_lt (Nat.succ_pos k) |>.mp hn)
    exact a.trans (mul_le_mul_of_nonneg_left
      (by linarith [log_le_log tp (show (t:ℝ) ≤ k by exact_mod_cast l)]) tp.le)
  have cut : t < r*(n+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self n)
  have w := split_cost (n:=(n:ℝ)) (k:=(k:ℝ)) (r:=(r:ℝ)) tp
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by exact_mod_cast hk)
    (by simp [r]) (by exact_mod_cast b) (by exact_mod_cast cut)
  linarith only [a,w,mul_le_mul_of_nonneg_left (lower (Nat.pos_of_ne_zero hn))
    (Nat.cast_nonneg (α:=ℝ) r)]

end
end Erdos287.Scheme13FactorialCharge
