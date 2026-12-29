import Erdos287.EbadiDivParity

/-! The exact negative sign on a separated prime triple. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


open scoped Pointwise

variable {U S : ℝ} {p q r : ℕ}

theorem triple_support (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (rs : (r:ℝ) ≤ S) (s2 : S < (p:ℝ)*q) :
    ((p*q*r).divisors.filter fun d : ℕ => 1 < d ∧ (d:ℝ) < ↑(p*q*r)/S) = {p,q,r} := by
  have rp := hr.pos
  have sp : 0 < S := (show 0 < (r:ℝ) by positivity).trans_le rs
  have low : (r:ℝ) < ↑(p*q*r)/S := by
    rw [lt_div_iff₀ sp,Nat.cast_mul,Nat.cast_mul,mul_comm (r:ℝ)]
    exact mul_lt_mul_of_pos_right s2 (by positivity)
  have high : (↑(p*q*r):ℝ)/S ≤ ↑(p*q) := by
    rw [div_le_iff₀ sp,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left rs (by positivity)
  ext d
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hd,lo,lt⟩
    have sm : d < p*q := Nat.cast_lt.mp (lt.trans_le high)
    rw [Nat.divisors_mul,Nat.divisors_mul,hp.divisors,hq.divisors,hr.divisors] at hd
    simp only [mem_mul,mem_insert,mem_singleton] at hd
    have l1 := Nat.mul_le_mul_left p qr.le
    have l2 := Nat.mul_le_mul_right q (pq.trans qr).le
    have l3 := Nat.le_mul_of_pos_right (p*q) rp
    rw [mul_comm r q] at l2
    rcases hd with ⟨_,⟨_,h₁,_,h₂,rfl⟩,_,h₃,rfl⟩
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl <;>
      (try simp only [one_mul,mul_one] at *) <;> try omega
    all_goals simp
  · intro h
    have dv : d ∣ p*q*r := by
      rcases h with rfl|rfl|rfl <;> simp [dvd_mul_of_dvd_left]
    refine ⟨Nat.mem_divisors.mpr ⟨dv,mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero)
      hr.ne_zero⟩,?_,(Nat.cast_le.mpr ?_).trans_lt low⟩
    · have := hp.one_lt
      omega
    · omega

theorem truncated_rough_triple (hu : 1 ≤ U) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (up : U < (p:ℝ)) (pq : p < q) (qr : q < r) (rs : (r:ℝ) ≤ S)
    (s2 : S < (p:ℝ)*q) : K U S (p*q*r) = -3 := by
  have pr := pq.trans qr
  have hs := (up.trans_le (Nat.cast_le.mpr pr.le)).le.trans rs
  have hn : 1 < p*q*r := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hp.one_lt
    hq.one_lt.le) hr.one_lt.le
  have hmin : U < ((p*q*r).minFac:ℝ) := by
    have dv := Nat.minFac_dvd (p*q*r)
    have prime := Nat.minFac_prime hn.ne'
    rcases prime.dvd_mul.mp dv with h|h
    · rcases prime.dvd_mul.mp h with t|t
      · rwa [(Nat.prime_dvd_prime_iff_eq prime hp).mp t]
      · rw [(Nat.prime_dvd_prime_iff_eq prime hq).mp t]
        exact up.trans (Nat.cast_lt.mpr pq)
    · rw [(Nat.prime_dvd_prime_iff_eq prime hr).mp h]
      exact up.trans (Nat.cast_lt.mpr pr)
  have cop := (Nat.coprime_primes hp hq).mpr pq.ne
  have cop2 := ((Nat.coprime_primes hp hr).mpr pr.ne).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)
  rw [truncated_rough_parity hu hs hn hmin,triple_support hp hq hr pq qr rs s2,
    isMultiplicative_moebius.map_mul_of_coprime cop2,isMultiplicative_moebius.map_mul_of_coprime cop,
    sum_insert (by simp [pq.ne,pr.ne]),sum_insert (by simp [qr.ne]),sum_singleton,
    moebius_apply_prime hp,moebius_apply_prime hq,moebius_apply_prime hr]
  norm_num

end
end Erdos287.EbadiDiv
