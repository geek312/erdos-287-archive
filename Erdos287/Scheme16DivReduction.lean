import Erdos287.Scheme16DivHarmonic

/-! Reducing arbitrary divisor weights to divisors at most the progression length. -/
namespace Erdos287.Scheme16Div
open Finset
set_option maxHeartbeats 700000

/-- One factor of logarithmic size at least half that of J.
Any oversize factor here is a single prime. -/
theorem block {J n : ℕ} (hj : 0 < J) (hn : J < n) :
    ∃ s : ℕ, s ∣ n ∧ J ≤ s^2 ∧ (s ≤ J ∨ Nat.Prime s) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases large : J ≤ p^2
    · exact ⟨p,dvd,large,.inr hp⟩
    have small : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) hp.pos
    have ds := Nat.div_dvd_of_dvd dvd
    by_cases h : J < n/p
    · obtain ⟨s,d,b,g⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) h
      exact ⟨s,dvd_trans d ds,b,g⟩
    refine ⟨n/p,ds,?_,.inl (le_of_not_gt h)⟩
    by_contra! l
    have strict := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge large) l
    rw [← mul_pow,Nat.mul_div_cancel' dvd,← sq] at strict
    exact not_lt_of_ge (Nat.pow_le_pow_left hn.le 2) strict

/-- The single small divisor can be chosen independently of the moment order. -/
theorem small_divisor {J n : ℕ} (B : ℕ) (hj : 0 < J) (hn : 0 < n) (bound : n^2 ≤ J^B) :
    ∃ t : ℕ, t ∣ n ∧ t ≤ J ∧ n.divisors.card ≤ (2*t.divisors.card)^B := by
  induction B generalizing n with
  | zero =>
    rw [pow_zero] at bound
    have : n = 1 := by nlinarith
    subst n
    exact ⟨1,dvd_rfl,hj,by simp⟩
  | succ B ih =>
    by_cases sm : n ≤ J
    · refine ⟨n,dvd_rfl,sm,?_⟩
      have pos : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
      exact le_trans (show n.divisors.card ≤ 2*n.divisors.card by omega)
        (le_self_pow₀ (by omega) (by omega))
    obtain ⟨s,dvd,b,g⟩ := block hj (lt_of_not_ge sm)
    have hs := Nat.pos_of_dvd_of_pos dvd hn
    have small : 0 < n/s := Nat.div_pos (Nat.le_of_dvd hn dvd) hs
    have hb : (n/s)^2 ≤ J^B := by
      apply Nat.le_of_mul_le_mul_right _ hj
      calc
        _ ≤ (n/s)^2 * s^2 := Nat.mul_le_mul_left _ b
        _ = n^2 := by rw [← mul_pow,Nat.div_mul_cancel dvd]
        _ ≤ _ := by simpa [pow_succ J B] using bound
    obtain ⟨t,d,tj,tc⟩ := ih small hb
    have dt := dvd_trans d (Nat.div_dvd_of_dvd dvd)
    have card := card_mul (n/s) s
    rw [Nat.div_mul_cancel dvd] at card
    have pos : 0 < t.divisors.card := card_pos.mpr
      ⟨1,Nat.one_mem_divisors.mpr (Nat.pos_of_dvd_of_pos dt hn).ne'⟩
    by_cases test : s.divisors.card ≤ 2*t.divisors.card
    · exact ⟨t,dt,tj,card.trans (by rw [pow_succ]; exact Nat.mul_le_mul tc test)⟩
    have sj := g.resolve_right fun h => by
      rw [h.divisors,card_pair (Ne.symm h.ne_one)] at test
      omega
    refine ⟨s,dvd,sj,card.trans ?_⟩
    rw [pow_succ]
    exact Nat.mul_le_mul (tc.trans (Nat.pow_le_pow_left (by omega) B)) (by omega)

theorem weight {J n : ℕ} (k B : ℕ) (hj : 0 < J) (hn : 0 < n) (bound : n ≤ J^B) :
    (n.divisors.card : ℝ)^k ≤ (2:ℝ)^(2*B*k) *
      ∑ t ∈ (Icc 1 J).filter (· ∣ n), (t.divisors.card : ℝ)^(2*B*k) := by
  have sqb : n^2 ≤ J^(2*B) := by
    rw [mul_comm 2 B,pow_mul]
    exact Nat.pow_le_pow_left bound _
  obtain ⟨t,d,tj,c⟩ := small_divisor _ hj hn sqb
  have inc : t ∈ (Icc 1 J).filter (· ∣ n) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos d hn,tj⟩,d⟩
  have real : (n.divisors.card:ℝ) ≤ ((2:ℝ)*t.divisors.card)^(2*B) := by exact_mod_cast c
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) real k)
  rw [← pow_mul,mul_pow]
  gcongr
  exact single_le_sum (f:=fun t : ℕ => (t.divisors.card : ℝ)^(2*B*k))
    (fun _ _ => by positivity) inc

end Erdos287.Scheme16Div

