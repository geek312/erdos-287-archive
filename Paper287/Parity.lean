import Erdos287PrimeTheory.Scheme18UnconditionalMobius

/-! Appendix A.3. Extend the existing moving-interval theorem to 2N.
This module depends on the separate historical parity development. -/

namespace Paper287.Parity
open Erdos287PrimeTheory.Fusion Finset Real Filter ErdosSeriesLimit
open scoped Classical
noncomputable section

open scoped ArithmeticFunction.Moebius

/-- The parity-model equality for an arbitrary finite decomposition of
the signed term, including an empty list of errors. -/
theorem residual_identity {ι : Type*} (S : Finset ℕ) (C : ℝ) (N : ℕ)
    (w : ℕ → ℝ) (R : ℝ) (J : Finset ι) (E : ι → ℝ)
    (decomp : mass S C N (fun m => w m * (μ m : ℝ)) = R + ∑ j ∈ J, E j) :
    mass S C N w - mass S C N (fun m => ind (triple N m)) - R = ∑ j ∈ J, E j := by
  have h := parity_exact_saturation S C N w
  rw [h.2.1, sub_zero, ← h.2.2, decomp]
  ring

theorem rescale (c : ℝ) {N : ℕ} (hn : 2 ≤ N) (d l u : ℕ) :
    movingError c N d l u = log ((2*N : ℕ) : ℝ) / log N * movingError c (2*N) d l u := by
  have h : 0 < log ((2*N : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  rw [movingError,movingError,mul_sub,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro m _
    unfold rhoPlus
    field_simp
  · rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv]
    field_simp

/-- The constant four is uniform in the endpoints, including empty intervals. -/
theorem moving_twice {c : ℝ} (base : MovingIntervals c)
    {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ moduli θ N, ∀ l u : ℕ, l ≤ u → u ≤ 2*N →
      |movingError c N d l u| * d * (log N) ^ a ≤ 4*N := by
  have tend : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have logLarge : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually (base θ hθ ht ⌈a⌉₊), eventually_ge_atTop 2,
    logLarge.eventually (eventually_ge_atTop 1)] with N b hn ll
  intro d hd l u hlu hu
  have nn : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have lp : 0 < log N := by linarith
  have dc : (N : ℝ) ≤ ((2*N : ℕ) : ℝ) := by push_cast; linarith
  have ll' := Real.log_le_log (by linarith) dc
  have mod : d ∈ moduli θ (2*N) := by
    obtain ⟨rng,q⟩ := mem_filter.mp hd
    obtain ⟨dl,du⟩ := mem_Icc.mp rng
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨dl,du.trans (Nat.floor_mono
      (Real.rpow_le_rpow (by positivity) dc hθ.le))⟩,q⟩
  have pw : (log N) ^ a ≤ log ((2*N : ℕ) : ℝ) ^ ⌈a⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow lp.le ll' ha.le).trans
      (Real.rpow_le_rpow_of_exponent_le (ll.trans ll') (Nat.le_ceil _))
  have ratio : log ((2*N : ℕ) : ℝ) / log N ≤ 2 := by
    rw [div_le_iff₀ lp,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num) nn]
  rw [rescale _ hn,abs_mul, abs_of_nonneg (div_nonneg (lp.le.trans ll') lp.le),
    mul_assoc _ _ (d : ℝ), mul_assoc _ (_ * (d : ℝ))]
  calc
    _ ≤ 2 * (|movingError c (2*N) d l u| * d * log ((2*N : ℕ) : ℝ) ^ ⌈a⌉₊) := by
      gcongr
    _ ≤ 2 * ((2*N : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (b d mod l u hlu hu) (by norm_num)
    _ = _ := by push_cast; ring

theorem parity_model {θ a : ℝ} (hθ : 0 < θ) (ht : θ < 1) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ moduli θ N, ∀ l u : ℕ, l ≤ u → u ≤ 2*N →
      |movingError twinPrimeConstant N d l u| * d * (log N) ^ a ≤ 4*N :=
  moving_twice unconditional_moving_interval_rho_plus hθ ht ha

/-- At the endpoint one may take N itself prime. No choice of an
implicit constant gives uniformity at any real exponent a > 1. -/
theorem endpoint_failure (c : ℝ) {a : ℝ} (ha : 1 < a) (K : ℝ) (N₀ : ℕ) :
    ∃ N ≥ N₀, N ∈ moduli 1 N ∧
      K * N < |movingError c N N 0 N| * N * (log N) ^ a := by
  have big : Tendsto (fun n : ℕ => log n ^ (a-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (big.eventually (eventually_gt_atTop K))
  obtain ⟨p,pm,hp⟩ := Nat.exists_infinite_primes (max (max m N₀) 3)
  have hp3 : 3 ≤ p := by omega
  have pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have lg : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨p,by omega,mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hp.pos,by simp⟩,hp.odd_iff.mpr hp3,hp.squarefree⟩,?_⟩
  have set : (Ioc 0 p).filter (fun m => p ∣ m) = {p} := by
    ext m
    rw [mem_filter,mem_Ioc,mem_singleton]
    constructor
    · exact fun h => le_antisymm h.1.2 (Nat.le_of_dvd h.1.1 h.2)
    · rintro rfl
      exact ⟨⟨hp.pos,le_rfl⟩,dvd_rfl⟩
  have t : (0 : ℝ) < Nat.totient p := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have b : (Nat.totient p : ℝ) ≤ p := by exact_mod_cast Nat.totient_le p
  rw [movingError,set,sum_singleton,rho_prime c p hp,Nat.cast_zero,sub_zero,zero_sub,
    abs_neg,abs_of_pos (by positivity)]
  have x : K < log p ^ (a-1) := hm p (by omega)
  rw [Real.rpow_sub lg, Real.rpow_one] at x
  calc
    _ < (log p ^ a / log p) * (p : ℝ) := mul_lt_mul_of_pos_right x pos
    _ = (p : ℝ) / ((p : ℝ) * log p) * p * log p ^ a := by field_simp
    _ ≤ _ := by gcongr

end
end Paper287.Parity
