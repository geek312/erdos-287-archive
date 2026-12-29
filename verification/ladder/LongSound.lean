import verification.ladder.LongTest
import Erdos287.PowerRange

/-! Soundness reduces to Mathlib's full Lucas criterion. The certificate
uses only two powers w and u to test all prime divisors of 6q^s. -/
namespace Erdos287.LongPower
open Erdos287Certificate
open Erdos287.Power (certify_sound Span pair_interval)
set_option maxHeartbeats 650000
set_option exponentiation.threshold 2048

theorem short {p q : ℕ} (hp : 0 < p) (hq : q < 2^40) (a : ℕ) :
    (powMod a q p : ZMod p) = (a : ZMod p)^q := by
  rw [powMod_eq _ _ _ hp (hq.trans_le (Nat.pow_le_pow_right (by decide) (by decide))),
    ← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq _ _

theorem repeatQ_spec {p q : ℕ} (hp : 0 < p) (hq : q < 2^40) (a s : ℕ) :
    (repeatQ q p a s : ZMod p) = (a : ZMod p)^(q^s) := by
  induction s with
  | zero =>
    rw [repeatQ,pow_zero,pow_one,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_modEq _ _
  | succ s ih =>
    rw [repeatQ,short hp hq,ih,pow_succ q,pow_mul]

theorem residue {p : ℕ} (hp : 1 < p) (x j : ℕ) :
    x^j % p = 1 ↔ (x : ZMod p)^j = 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff]
  change _ ↔ _ = 1 % p
  rw [Nat.mod_eq_of_lt hp]

theorem lucas_sound {q s a : ℕ} (hq : q.Prime) (hs : 0 < s)
    (hl : q < 2^40) (h : lucas q s a = true) : (6*q^s+1).Prime := by
  let p := 6*q^s+1
  let w := repeatQ q p a (s-1)
  let u := powMod w q p
  have hp : 1 < p := Nat.lt_add_of_pos_left (by have := hq.pos; positivity)
  have hp' : 0 < p := by omega
  have hw : (w : ZMod p) = (a : ZMod p)^(q^(s-1)) := repeatQ_spec hp' hl a _
  have hu : (u : ZMod p) = (a : ZMod p)^(q^s) := by
    rw [show u = powMod w q p from rfl,short hp' hl,hw,← pow_mul,← pow_succ,
      Nat.sub_add_cancel hs]
  change (u^6 % p == 1 && !(u^3 % p == 1) && !(u^2 % p == 1) && !(w^6 % p == 1)) = true at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,ne_eq,
    residue hp,hu,hw,← pow_mul] at h
  obtain ⟨⟨⟨yes,two⟩,three⟩,last⟩ := h
  have de : p - 1 = q^s*6 := by simp [p, mul_comm]
  refine lucas_primality p (a : ZMod p) (by rw [de];exact yes) ?_
  intro r hr dv
  rw [de] at dv ⊢
  rcases hr.dvd_mul.mp dv with hq'|h6
  · have er := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hq')
    subst r
    have e : q^s*6 = q^(s-1)*6*q := by
      rw [mul_right_comm _ 6 q, ← pow_succ,Nat.sub_add_cancel hs]
    rw [e,Nat.mul_div_cancel _ hq.pos]
    exact last
  · have h6' : r ∣ 2*3 := h6
    rcases hr.dvd_mul.mp h6' with h2|h3
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2,
        show q^s*6 = q^s*3*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact two
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3,
        show q^s*6 = q^s*2*3 by ring,Nat.mul_div_cancel _ (by decide : 0 < 3)]
      exact three

theorem valid_prime {r : Erdos287.Power.Row} {a : ℕ} (h : valid r a = true) :
    r.q.Prime ∧ 0 < r.s ∧ 2436559 < r.q ∧ (r.z+1).Prime := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨big,small,hs⟩,tree⟩,ok⟩ := h
  have hq := certify_sound (by simp [Nat.prime_two]) tree
  exact ⟨hq,hs,big,lucas_sound hq hs small ok⟩

theorem span_of_valid {r : Erdos287.Power.Row} {a : ℕ} (h : valid r a = true) :
    Span r.z r.stop := by
  obtain ⟨hq,hs,big,hp⟩ := valid_prime h
  intro M lo hi
  apply pair_interval hq hs big hp lo
  have hm : M*100 ≤ 271*r.z := (Nat.le_div_iff_mul_le (by decide : 0<100)).mp hi
  have hm' : (M:ℝ)*100 ≤ 271*(r.z:ℝ) := by exact_mod_cast hm
  change (M:ℝ) ≤ Real.exp 1 * (r.z:ℝ)
  linarith only [hm',mul_le_mul_of_nonneg_right
    (show (271:ℝ)/100 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    (Nat.cast_nonneg (α := ℝ) r.z)]

theorem test_sound {l u : ℕ} {rows : List Entry} (ok : test l u rows = true) :
    Span l u := by
  induction rows generalizing l with
  | nil =>
    simp only [test,decide_eq_true_eq] at ok
    intro M lo hi
    omega
  | cons entry xs ih =>
    obtain ⟨r,a⟩ := entry
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro M lo hi
    by_cases e : M ≤ r.stop
    · exact span_of_valid ok.1.1 M (ok.1.2.trans_lt lo) e
    · exact ih ok.2 M (by omega) hi

end Erdos287.LongPower
