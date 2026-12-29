import Erdos287GapTheory.Combinatorics.Arithmetic

namespace Erdos287GapTheory
open Finset

private theorem lcm_split {a b : ℕ} (ha : 0 < a) (hb : b ≤ a) :
    Nat.lcmUpto (a+b) ∣ Nat.lcmUpto a * (a+b).choose b := by
  have hc : (a+b).choose b ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply (Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) hc)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hc,
      Finsupp.add_apply,Nat.factorization_lcmUpto _ hp,
      Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    have sub : Ioc (p.log a) (p.log (a+b)) ⊆
        (Ico 1 (p.log (a+b)).succ).filter (fun i => p^i ≤ b%p^i + a%p^i) := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have hpow := Nat.lt_pow_of_log_lt hp.one_lt hl
      have htop := Nat.pow_le_of_le_log (by omega : a+b ≠ 0) hu
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by
        rw [Nat.mod_eq_of_lt (hb.trans_lt hpow),Nat.mod_eq_of_lt hpow]; omega⟩
    have := card_le_card sub
    rw [Nat.card_Ioc] at this
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [Nat.lcmUpto]
    rcases n with _ | n
    · norm_num [Nat.lcmUpto]
    let a := (n+3)/2
    let b := (n+2)/2
    have hab : a+b=n+2 := by dsimp [a,b]; omega
    have hba : b≤a := by dsimp [a,b]; omega
    have hal : a<n+2 := by dsimp [a]; omega
    have hapos : 0<a := by dsimp [a]; omega
    have hd := lcm_split hapos hba
    rw [hab] at hd
    have hpos : 0 < Nat.lcmUpto a * (n+2).choose b :=
      Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))
    calc
      Nat.lcmUpto (n+2) ≤ Nat.lcmUpto a * (n+2).choose b := Nat.le_of_dvd hpos hd
      _ ≤ 4^a * 2^(n+1) := Nat.mul_le_mul (ih _ hal) (Nat.choose_succ_le_two_pow (n+1) b)
      _ ≤ 4^(n+2) := by
        rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [a]
        omega

theorem obstruction_le_exponential (C : ℕ) : B C ≤ C*4^C :=
  (B_le_mul_lcmUpto C).trans (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow C))

theorem growing_cap {C M : ℕ} (hM : 0<M) (hC : 4*(C:ℝ) ≤ Real.log M) :
    (C+1)*B C < M := by
  have hE := Real.add_one_le_exp (C:ℝ)
  have hE' : (C:ℝ)<Real.exp C := by linarith
  have hfour : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9,Real.exp_pos 1]
  have hpow : (4:ℝ)^C ≤ Real.exp (C*2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hfour _
  have hp : (C:ℝ)*((C:ℝ)+1) < Real.exp C * Real.exp C :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hE' hE (by positivity) (Real.exp_pos _)
  have hc : (B C:ℝ) ≤ (C:ℝ)*4^C := by exact_mod_cast obstruction_le_exponential C
  have calcM : ((C:ℝ)+1)*B C < M := calc
    _ ≤ ((C:ℝ)*((C:ℝ)+1))*4^C := by nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (C:ℝ)+1)]
    _ < (Real.exp C*Real.exp C)*Real.exp (C*2) :=
      (mul_lt_mul_of_pos_right hp (by positivity)).trans_le
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = Real.exp (4*C) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ M := by simpa [Real.exp_log (by exact_mod_cast hM : 0 < (M:ℝ))] using Real.exp_le_exp.mpr hC
  exact_mod_cast calcM

end Erdos287GapTheory
