import Erdos287.Scheme16GreedyPools

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {M N d : ℕ} {A P R D : Finset ℕ} {c : ℝ}

structure Economy (M d N : ℕ) (R : Finset ℕ) (c : ℝ) : Prop where
  mp : 0 < M
  dp : 0 < d
  cap : cut N ≤ Nat.sqrt M
  cap' : Nat.sqrt M ≤ 20*N
  large : 1 ≤ c*M
  reserve : (R.card:ℝ) ≤ c*M
  small : 2/log M ≤ c
  unit : 2/(M:ℝ) ≤ κ N/d
  step : κ N/d ≤ 1/2/log M
  loss : 2*(R.card:ℝ)/M ≤ 1/2/log M

theorem economy (K : ℕ) (cp : 0 < c) : ∀ᶠ M : ℕ in atTop,
    ∀ (R : Finset ℕ) (d N : ℕ), R.card ≤ K*Nat.sqrt M → Nat.sqrt M ≤ d →
    d ≤ 10*Nat.sqrt M → M/d = N → Economy M d N R c := by
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨L,hL⟩ := eventually_atTop.mp base
  filter_upwards [eventually_ge_atTop ((20*(L+1))^2),
    (tendsto_log_atTop.comp mt).eventually_ge_atTop (2/c),mt.eventually
      (Scheme15Band.log_powers_small 1 (8*((K:ℝ)+1)) (1/2) (by positivity) (by norm_num))]
    with M big long root R d N sz dl du eq
  let S := Nat.sqrt M
  have sl : 20*(L+1) ≤ S := Nat.le_sqrt'.mpr big
  have sp : 0<S := by omega
  have dp : 0<d := by omega
  have ml : S*S ≤ M := Nat.sqrt_le M
  have ms : M < (S+1)*(S+1) := Nat.lt_succ_sqrt M
  have mp : 0<M := (Nat.mul_pos sp sp).trans_le ml
  have bot : S ≤ (N+1)*10 := by
    apply Nat.le_of_mul_le_mul_right _ sp
    calc
      _ ≤ M := ml
      _ ≤ (N+1)*d := ((Nat.div_lt_iff_lt_mul dp).mp (show M/d < N+1 by omega)).le
      _ ≤ (N+1)*(10*S) := Nat.mul_le_mul_left _ du
      _ = _ := by ring
  have nu : S ≤ 20*N := by omega
  have nd : N*d ≤ M := (Nat.le_div_iff_mul_le dp).mp eq.ge
  have hN := hL N (by omega)
  have cap : cut N ≤ S := by
    have a : N ≤ M := eq ▸ Nat.div_le_self M d
    exact (cut_le (by omega)).trans (Nat.sqrt_le_sqrt a)
  have s : (1:ℝ) ≤ S := by exact_mod_cast sp
  have m : (0:ℝ) < M := by exact_mod_cast mp
  have δ : (0:ℝ) < d := by exact_mod_cast dp
  change 2/c ≤ log M at long
  have l := lt_of_lt_of_le (show 0 < 2/c by positivity) long
  have small : 2/log M ≤ c := by
    rw [div_le_iff₀ l,mul_comm];exact (div_le_iff₀ cp).mp long
  change 8*((K:ℝ)+1)*(log M)^1 ≤ (M:ℝ)^((1:ℝ)/2) at root
  rw [pow_one,← Real.sqrt_eq_rpow] at root
  have a : √(M:ℝ) < (S:ℝ)+1 := by
    rw [Real.sqrt_lt' (by positivity),sq]
    exact_mod_cast ms
  have dr : (S:ℝ) ≤ d := by exact_mod_cast dl
  have smallK : 4*(K:ℝ)*log M ≤ S := by linarith only [root,a,s,l]
  have sd : 2*log M ≤ (d:ℝ) := by
    linarith only [root,a,s,l,dr,mul_nonneg (Nat.cast_nonneg K) l.le]
  have sm : (S:ℝ)*S ≤ M := by exact_mod_cast ml
  have r : (R.card:ℝ) ≤ K*(S:ℝ) := by exact_mod_cast sz
  have fourK : 4*R.card*log M ≤ (M:ℝ) := by
    linarith only [sm,mul_le_mul_of_nonneg_right r l.le,
      mul_le_mul_of_nonneg_right smallK (Nat.cast_nonneg S)]
  have large : 1 ≤ c*M := by
    have e : log M ≤ (M:ℝ) := by linarith only [Real.log_le_sub_one_of_pos m]
    have z := (div_le_iff₀ cp).mp long
    linarith only [z,mul_le_mul_of_nonneg_right e cp.le]
  have rm : (R.card:ℝ) ≤ c*M := by
    apply le_of_mul_le_mul_right _ l
    linarith only [fourK,mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp long) m.le,m]
  refine ⟨mp,dp,cap,nu,large,rm,small,?_,?_,?_⟩
  · rw [div_le_div_iff₀ m δ]
    have f : (N:ℝ)*d ≤ M := by exact_mod_cast nd
    linarith only [mul_le_mul_of_nonneg_right hN.2.2.2.2.1 δ.le,
      mul_le_mul_of_nonneg_left f hN.2.1.le]
  · rw [div_le_div_iff₀ δ l]
    linarith only [sd,l,mul_le_mul_of_nonneg_right hN.2.2.1 l.le]
  rw [div_le_div_iff₀ m l]
  linarith only [fourK]

theorem holes (C : ℝ) (hc : 1 ≤ C) (cp : 0<c) :
    ∀ᶠ M : ℕ in atTop, C*log (log M)/log M*M ≤ c*M := by
  have m := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t := tendsto_log_atTop.comp m
  filter_upwards [t.eventually_gt_atTop 1,t.eventually
    (Scheme15Band.log_powers_small 1 (C/c) 1
      (div_pos (zero_lt_one.trans_le hc) cp) (by norm_num))] with M q h
  change 1 < log M at q
  change C/c * (log (log M))^1 ≤ (log M)^(1:ℝ) at h
  rw [pow_one,Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ cp] at h
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (zero_lt_one.trans q)).mpr
    (by linarith only [h])) (Nat.cast_nonneg _)

end
end Erdos287.Scheme16Greedy
