import Erdos287.Scheme2ParityLock

namespace Erdos287
open Real Scheme2

/-- Numerical transfer from Dusart, Proposition 5.4, stated here as a premise. -/
theorem uniform_short_intervals_of_dusart
    (dusart : ∀ x : ℝ, 89693 ≤ x → ∃ p : ℕ, Nat.Prime p ∧
      x < p ∧ (p:ℝ) ≤ x*(1+1/(log x)^3))
    {M : ℕ} (large : 2*10^200 < M) : UniformShortIntervalPrimes M (459^3) := by
  refine ⟨by decide,?_⟩
  intro x lo hi
  have low : 4*10^199 ≤ x := by omega
  have low' : (4*10^199:ℝ) ≤ x := by exact_mod_cast low
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have e : exp 1 ≤ 2719/1000 := by linarith [Real.exp_one_lt_d9]
  have small : exp 459 < (4*10^199:ℝ) := calc
    exp 459 = (exp 1)^459 := by simpa using Real.exp_nat_mul 1 459
    _ ≤ (2719/1000:ℝ)^459 := pow_le_pow_left₀ (exp_pos _).le e _
    _ < _ := by
      rw [div_pow]
      apply (div_lt_iff₀ (by positivity)).mpr
      exact_mod_cast (by decide +kernel : (2719:ℕ)^459 < 4*10^199*1000^459)
  have logbound : (459:ℝ) ≤ log x := ((lt_log_iff_exp_lt xp).mpr (small.trans_le low')).le
  obtain ⟨p,hp,lt,ub⟩ := dusart x (by exact_mod_cast (show 89693 ≤ x by omega))
  have cb : (459:ℝ)^3 ≤ (log x)^3 := pow_le_pow_left₀ (by norm_num) logbound 3
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<459^3) cb
  have upper := ub.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) inv) xp.le)
  have lt' : x < p := by exact_mod_cast lt
  have natBound : 459^3*(p-x) ≤ x := by
    have sub : (459:ℝ)^3*((p:ℝ)-x) ≤ x := by linarith
    exact_mod_cast (by rwa [Nat.cast_sub lt'.le] : (459:ℝ)^3*((p-x:ℕ):ℝ) ≤ x)
  exact ⟨p,hp,lt',by omega⟩

end Erdos287
