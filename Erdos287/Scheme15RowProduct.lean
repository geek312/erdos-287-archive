import Erdos287.Scheme14DigitLCM

/-! Products of four divisors of a small lcm. A prescribed prime power
can be introduced in the first factor when its prime avoids all four
original factors. -/
namespace Erdos287.Scheme15Pool
open Scheme14Digit
noncomputable section
set_option maxHeartbeats 800000

variable {M q p a b c d : ℕ}

theorem lcm_power {X : ℕ} (hp : 0 < X) (e : ℕ) :
    Nat.lcmUpto X ^ e ∣ Nat.lcmUpto (X^e) := by
  apply (Nat.factorization_prime_le_iff_dvd
    (pow_ne_zero e (Nat.lcmUpto_ne_zero X)) (Nat.lcmUpto_ne_zero _)).mp
  intro r hr
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_lcmUpto _ hr,Nat.factorization_lcmUpto _ hr]
  apply Nat.le_log_of_pow_le hr.one_lt
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self r hp.ne') _

theorem four_lcm (mp : 0<M) :
    Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊ ^ 4 ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/10)⌋₊ := by
  have pos : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from mp)
  have lower := Real.one_le_rpow pos (by norm_num : 0 ≤ (1:ℝ)/40)
  have hp : 0 < ⌊(M:ℝ)^((1:ℝ)/40)⌋₊ := Nat.le_floor (by simpa using lower)
  apply (lcm_power hp 4).trans
  apply mono_lcm
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans lower)) 4).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem base_dvd (mp : 0<M)
    (ha : a ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊)
    (hb : b ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊)
    (hc : c ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊)
    (hd : d ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊) :
    a*b*c*d ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/10)⌋₊ := by
  refine dvd_trans ?_ (four_lcm mp)
  rw [show (4:ℕ) = 2+1+1 by decide,pow_succ,pow_succ,pow_two]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hb) hc) hd

theorem product_dvd (mp : 0<M) (hp : p.Prime) (cut : q ≤ ⌊(M:ℝ)^((1:ℝ)/10)⌋₊)
    (hq : ∃ k : ℕ, q = p^(k+1))
    (na : ¬ p ∣ a) (nb : ¬ p ∣ b) (nc : ¬ p ∣ c) (nd : ¬ p ∣ d)
    (ha : a ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊)
    (hb : b ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊)
    (hc : c ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊)
    (hd : d ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊) :
    q*a*b*c*d ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/10)⌋₊ := by
  obtain ⟨k,rfl⟩ := hq
  have h : p.Coprime (a*b*c*d) :=
    (((hp.coprime_iff_not_dvd.mpr na).mul_right (hp.coprime_iff_not_dvd.mpr nb)).mul_right
      (hp.coprime_iff_not_dvd.mpr nc)).mul_right (hp.coprime_iff_not_dvd.mpr nd)
  rw [show p^(k+1)*a*b*c*d = p^(k+1)*(a*b*c*d) by ring]
  exact (h.pow_left _).mul_dvd_of_dvd_of_dvd (member_lcm (pow_pos hp.pos _) cut)
    (base_dvd mp ha hb hc hd)

end
end Erdos287.Scheme15Pool
