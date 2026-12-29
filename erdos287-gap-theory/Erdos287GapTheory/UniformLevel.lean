import Erdos287GapTheory.PrimeRemainder

namespace Erdos287GapTheory.AffineSieve
open Finset Filter ElliottHalberstamConjecture
open scoped Topology
noncomputable section

/-- Eventually the actual divisor cutoff is within the unconditional
level 0.49, simultaneously for all permitted slopes and both endpoints. -/
theorem uniform_modulus_level : ∀ᶠ N : ℕ in atTop,
    ∀ (W a x : ℕ), 0<W → (W:ℝ)≤(Real.log N)^4 → a≤W → N≤x →
    let P := preMod W (smallCut N)
    let U := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    a*P*U^2≤⌊(x:ℝ)^(49/100:ℝ)⌋₊ ∧ a*P*U^2≤x := by
  have hl := ((isLittleO_log_rpow_rpow_atTop (41/5:ℝ) (show (0:ℝ)<1/1000 by norm_num)).bound zero_lt_one)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually hl, (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with N H logN N1
  intro W a x hW scale ha hx P U
  have Npos : 0<(N:ℝ) := by exact_mod_cast (show 0<N from N1)
  have logpos : 0<Real.log N := by change 1≤Real.log N at logN; linarith
  have small : (Real.log N)^(41/5:ℝ)≤(N:ℝ)^(1/1000:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg logpos.le _),abs_of_nonneg (Real.rpow_nonneg Npos.le _),one_mul] using H
  have pp := (preMod_bound hW logN scale).2
  have ap : (a:ℝ)*(P:ℝ)≤(Real.log N)^(41/5:ℝ) := by
    have aa : (a:ℝ)≤(Real.log N)^(4:ℝ) := by
      rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
      exact (Nat.cast_le.mpr ha).trans scale
    calc
      _ ≤ (Real.log N)^(4:ℝ)*(Real.log N)^(21/5:ℝ) := mul_le_mul aa pp (Nat.cast_nonneg _) (Real.rpow_nonneg logpos.le _)
      _ = _ := by rw [← Real.rpow_add logpos]; norm_num
  have uu : (U:ℝ)^2≤(N:ℝ)^(489/1000:ℝ) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg U) (Nat.floor_le (Real.rpow_nonneg Npos.le (489/2000:ℝ))) 2
    apply hh.trans_eq
    rw [← Real.rpow_natCast,← Real.rpow_mul Npos.le]; norm_num
  have dist : ((a*P*U^2:ℕ):ℝ)≤(x:ℝ)^(49/100:ℝ) := by
    push_cast
    calc
      _ ≤ (N:ℝ)^(1/1000:ℝ)*(N:ℝ)^(489/1000:ℝ) := mul_le_mul (ap.trans small) uu (by positivity) (by positivity)
      _ = (N:ℝ)^(49/100:ℝ) := by rw [← Real.rpow_add Npos]; norm_num
      _ ≤ _ := Real.rpow_le_rpow Npos.le (Nat.cast_le.mpr hx) (by norm_num)
  refine ⟨(Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr dist,?_⟩
  exact_mod_cast dist.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast N1.trans hx) (by norm_num))

theorem uniform_endpoint_level : ∀ᶠ N : ℕ in atTop,
    ∀ (W a : ℕ), 0<W → (W:ℝ)≤(Real.log N)^4 → 0<a → a≤W →
    let P := preMod W (smallCut N)
    let U := ⌊(N:ℝ)^(489/2000:ℝ)⌋₊
    ∀ x∈({a*N,a*(8*N/5)+1} : Finset ℕ), a*P*U^2≤⌊(x:ℝ)^(49/100:ℝ)⌋₊ ∧ a*P*U^2≤x := by
  filter_upwards [uniform_modulus_level] with N h
  intro W a hW hs ha haw P U x hx
  have lo : N≤a*N := Nat.le_mul_of_pos_left _ ha
  have hh : N≤8*N/5 := by omega
  apply h W a x hW hs haw
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact lo
  · exact (lo.trans (Nat.mul_le_mul_left a hh)).trans (Nat.le_succ _)
end
end Erdos287GapTheory.AffineSieve
