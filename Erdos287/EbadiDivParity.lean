import Erdos287.EbadiDivExtract

/-! The truncated rough parity identity, with the endpoint included. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


variable {U S : ℝ} {n r s : ℕ}

theorem beta_rough (hu : 1 ≤ U) (hs : 1 < s) (rough : Rough U s) : beta U s = -1 := by
  have single : (s.divisors.filter fun d : ℕ => (d:ℝ) ≤ U) = {1} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega),by simpa using hu⟩,?_⟩
    intro d hd
    obtain ⟨dmem,dl⟩ := mem_filter.mp hd
    have pos := Nat.pos_of_mem_divisors dmem
    have low := mt (rough.lower (Nat.dvd_of_mem_divisors dmem)) (not_lt.mpr dl)
    omega
  rw [beta,if_neg hs.ne',zero_sub,single,sum_singleton,moebius_apply_one]

theorem parity_term (hu : 1 ≤ U) (hs : U ≤ S) (hn : 1 < n) (rough : Rough U n)
    (hr : r ∈ n.divisors) :
    term U S r (n/r) + μ r =
    (if r = 1 then 1 else 0) + (if r = n then μ n else 0) +
      (if 1 < r ∧ (r:ℝ) < n/S then μ r else 0) := by
  have nr : n ≠ 0 := by omega
  have dr := Nat.dvd_of_mem_divisors hr
  have rp := Nat.pos_of_mem_divisors hr
  have sr := Nat.div_dvd_of_dvd dr
  have sp := Nat.pos_of_dvd_of_pos sr (Nat.pos_of_ne_zero nr)
  have sl : 1 ≤ S := hu.trans hs
  by_cases r1 : r = 1
  · subst r
    simp [term,not_lt.mpr hu,hn.ne]
  by_cases rn : r = n
  · subst r
    have small : (n:ℝ)/S ≤ n := div_le_self (by positivity) sl
    simp [term,Nat.div_self (Nat.pos_of_ne_zero nr),not_lt.mpr hu,hn.ne',small.not_gt]
  have ro : 1 < r := by omega
  have so : 1 < n/r := by
    by_contra! bad
    have eq : n/r = 1 := by omega
    exact rn (by simpa [eq] using Nat.mul_div_cancel' dr)
  have iff : (r:ℝ) < n/S ↔ S < (↑(n/r):ℝ) := by
    rw [lt_div_iff₀ (zero_lt_one.trans_le sl)]
    have eq : (n:ℝ) = (r:ℝ)*↑(n/r) := by exact_mod_cast (Nat.mul_div_cancel' dr).symm
    conv => lhs; rhs; rw [eq]
    exact mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < r)
  have bs := beta_rough hu so (show Rough U (n/r) from
    fun p hp ps => rough p hp (dvd_trans ps sr))
  unfold term
  rw [bs,if_neg r1,if_neg rn]
  simp only [rough.lower dr ro,rough.lower sr so,ro,iff,true_and]
  rcases le_or_gt (↑(n/r):ℝ) S with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_ge]

theorem truncated_rough_parity (hu : 1 ≤ U) (hs : U ≤ S)
    (hn : 1 < n) (h : U < (n.minFac:ℝ)) :
    K U S n = 1 + μ n + ∑ r ∈ n.divisors with 1 < (r:ℕ) ∧ (r:ℝ) < n/S, μ r := by
  have nz : n ≠ 0 := by omega
  have eq := sum_congr (s₁ := n.divisors) rfl
    (fun r hr => parity_term hu hs hn (Rough.of_minFac h) (r := r) hr)
  rw [sum_add_distrib,moebius_sum_zero hn,add_zero,sum_add_distrib,sum_add_distrib,
    sum_ite_eq',sum_ite_eq',if_pos (Nat.one_mem_divisors.mpr nz),
    if_pos (Nat.mem_divisors_self n nz)] at eq
  rw [K,Nat.sum_divisorsAntidiagonal (term U S),sum_filter]
  exact eq

theorem truncated_rough_exact (hu : 1 ≤ U) (hs : U ≤ S)
    (hn : 1 < n) (h : U < (n.minFac:ℝ)) (small : (n:ℝ) ≤ n.minFac*S) :
    K U S n = 1 + μ n := by
  rw [truncated_rough_parity hu hs hn h]
  suffices (∑ r ∈ n.divisors with 1 < (r:ℕ) ∧ (r:ℝ) < n/S, μ r) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro r hr
  obtain ⟨d,lo,hi⟩ := mem_filter.mp hr
  exact (hi.not_ge (((div_le_iff₀ (zero_lt_one.trans_le (hu.trans hs))).mpr small).trans
    (Nat.cast_le.mpr (Nat.minFac_le_of_dvd lo (Nat.dvd_of_mem_divisors d))))).elim

end
end Erdos287.EbadiDiv
