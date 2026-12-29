import Erdos287GapTheory.PreSieveCRT

/-! Uniform main-term lower bounds for the actual affine window.
The modulus-one unweighted discrepancy vanishes identically. Instead
we retain the donor's Mangoldt discrepancy at modulus one. -/
namespace Erdos287.Scheme10Mass
open Finset Filter Real Chebyshev Erdos287GapTheory OAI.LargePrimeGaps
open scoped Topology

theorem theta_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |Chebyshev.theta n - (n:ℝ)| ≤ ε*n := by
  obtain ⟨C,hC,bd⟩ := endpoint_polynomial 0 1 (by norm_num) (by norm_num)
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [nt.eventually bd, (Real.tendsto_log_atTop.comp nt).eventually_ge_atTop (2*C/ε),
      (Real.tendsto_sqrt_atTop.comp nt).eventually_ge_atTop (2*D/ε)] with n hb hl hs
  change 2*C/ε ≤ Real.log n at hl
  change 2*D/ε ≤ √(n:ℝ) at hs
  have hp : 0 < Real.log n := lt_of_lt_of_le (by positivity) hl
  have em : |Chebyshev.psi n-(n:ℝ)| ≤ C * n / Real.log n := by
    have hd := endpointClassError_le n (q:=1) (c:=0) (by decide) (by decide)
    have hq : (endpointError (n:ℝ) 1 : ℝ) ≤ C * n / Real.log n := by
      simpa [Real.rpow_neg hp.le,div_eq_mul_inv] using hb
    simpa [Chebyshev.psi,residuePrefix,residueSlice,Nat.mod_one] using hd.trans hq
  have hc : C*n / Real.log n ≤ ε*n/2 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl) (Nat.cast_nonneg (α:=ℝ) n)]
  have hh : D * √(n:ℝ) ≤ ε*n/2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hs) (Real.sqrt_nonneg (n:ℝ))
    rw [mul_right_comm _ ε,Real.mul_self_sqrt (Nat.cast_nonneg n)] at h
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (em.trans hc)
  exact abs_le.mpr ⟨by linarith [(hD n).trans hh],by linarith [Chebyshev.theta_le_psi n]⟩

theorem theta_window {U L : ℕ} (h : L ≤ U) :
    Chebyshev.theta U - Chebyshev.theta L ≤
    ((U.primeCounting:ℝ)-L.primeCounting)*Real.log U := by
  have sub : L.primesLE ⊆ U.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,
    ←sum_sdiff_eq_sub sub]
  calc
    _ ≤ ∑ _p ∈ U.primesLE \ L.primesLE, Real.log U := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hh := (mem_sdiff.mp hp).1
      exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hh).pos)
        (by exact_mod_cast Nat.le_of_mem_primesLE hh)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
        Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]


/-- The endpoints are the actual dilates used in projected_prime_remainder.
One onset works for the full polylogarithmic range of slopes. -/
theorem uniform_prime_mass {c : ℝ} (hc : 0 < c) (hc' : c < 3/5) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ (Real.log N)^4 →
      let U := a*(8*N/5)+1
      let L := a*N
      c * (a:ℝ) * N / Real.log N ≤ (U.primeCounting:ℝ)-L.primeCounting := by
  let ε : ℝ := (3/5-c)/5
  have he : 0 < ε := by unfold ε; linarith
  have loss : c*(1+ε) ≤ 3/5-4*ε := by
    nlinarith [show c+5*ε=3/5 by unfold ε;ring]
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (theta_error he)
  have scale := (isLittleO_log_rpow_rpow_atTop (4:ℝ) he).bound (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (5:ℕ),
    nt.eventually_ge_atTop (1/ε),nt.eventually scale] with N hN h5 hε hscale
  intro a ha hb U L
  have npos : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have hp := Real.log_pos npos
  have np : (0:ℝ) < N := by linarith
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have pl : 0 < (L:ℝ) := by unfold L; positivity
  have hL : N ≤ L := Nat.le_mul_of_pos_left _ ha
  have hU : L ≤ U := (Nat.mul_le_mul_left a (by omega : N≤8*N/5)).trans (Nat.le_succ _)
  have pu : 0 < (U:ℝ) := pl.trans_le (Nat.cast_le.mpr hU)
  have ub : (U:ℝ) ≤ 2*L := by
    have hn : a*(8*N/5)+1 ≤ 2*(a*N) := by
      have h := Nat.mul_le_mul_left a (show 8*N/5+1 ≤ 2*N by omega)
      rw [Nat.mul_add,Nat.mul_one,mul_left_comm a 2 N] at h
      omega
    exact_mod_cast hn
  have lb : (8/5-ε)*(L:ℝ) ≤ U := by
    have hn : 8*(N:ℝ) ≤ 5*((↑(8*N/5:ℕ):ℝ)+1) := by
      exact_mod_cast (show 8*N ≤ 5*(8*N/5+1) by omega)
    have hh := (div_le_iff₀ he).mp (show 1/ε ≤ (N:ℝ) from hε)
    have h : (8/5-ε)*(N:ℝ) ≤ (↑(8*N/5:ℕ):ℝ) := by linarith
    change (8/5-ε)*(↑(a*N:ℕ):ℝ) ≤ (↑(a*(8*N/5)+1:ℕ):ℝ)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left h ap.le]
  have logs : Real.log U ≤ (1+ε)*Real.log N := by
    have hs : (Real.log N)^4 ≤ 1/2 * (N:ℝ)^ε := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp.le _),
        abs_of_nonneg (Real.rpow_nonneg np.le _),show (4:ℝ)=(4:ℕ) by norm_num,
        Real.rpow_natCast,abs_of_nonneg (pow_nonneg hp.le 4)] using hscale
    have u : (U:ℝ) ≤ (N:ℝ)^(1+ε) := by
      rw [Real.rpow_add np, Real.rpow_one]
      apply le_trans ub
      change 2*(↑(a*N:ℕ):ℝ) ≤ _
      rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right (hb.trans hs) np.le]
    exact (Real.log_le_log pu u).trans_eq (Real.log_rpow np _)
  have thU := (abs_le.mp (hn₀ U (hN.trans (hL.trans hU)))).1
  have thL := (abs_le.mp (hn₀ L (hN.trans hL))).2
  have gap : c*(1+ε)*L ≤ ((U.primeCounting:ℝ)-L.primeCounting)*Real.log U := by
    refine le_trans ?_ (theta_window hU)
    linarith only [mul_le_mul_of_nonneg_right loss pl.le,lb,thU,thL,mul_le_mul_of_nonneg_left ub he.le]
  have counts : 0 ≤ (U.primeCounting:ℝ)-L.primeCounting :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.monotone_primeCounting hU))
  have endpt := gap.trans (mul_le_mul_of_nonneg_left logs counts)
  have ident : (L:ℝ) = (a:ℝ)*N := Nat.cast_mul _ _
  rw [ident] at endpt
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+ε)
  linarith only [endpt]

open Erdos287GapTheory.AffineSieve

/-- The slope itself need not divide the pre-sieving modulus.
It is enough that every prime dividing the slope divides that modulus. -/
theorem normalized_prime_mass {c : ℝ} (hc : 0 < c) (hc' : c < 3/5) :
    ∀ᶠ N : ℕ in atTop, ∀ W a : ℕ, 0 < W → (W:ℝ) ≤ (Real.log N)^4 → a ∣ W →
      let U := a*(8*N/5)+1
      let L := a*N
      let P := preMod W (smallCut N)
      c * (N:ℝ) / Real.log N / (P.totient:ℝ) ≤
        ((U.primeCounting:ℝ)-L.primeCounting)/((a*P).totient:ℝ) := by
  filter_upwards [uniform_prime_mass hc hc'] with N h
  intro W a hw hscale hd U L P
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hd hw
  have hp : 0 < P := Nat.mul_pos (Finset.prod_pos (fun p hh => Nat.pos_of_mem_primeFactors hh))
    (primorial_pos _)
  have sub : a.primeFactors ⊆ P.primeFactors := by
    intro p hin
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hin
    exact Nat.mem_primeFactors.mpr ⟨pr,prime_dvd_preMod pr hw.ne' (.inl (dv.trans hd)),hp.ne'⟩
  rw [phi_slope_presieve ha.ne' hp.ne' sub,Nat.cast_mul, div_mul_eq_div_div]
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  refine div_le_div_of_nonneg_right ((le_div_iff₀ ap).mpr ?_) (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div]
  have hh := h a ha ((Nat.cast_le.mpr (Nat.le_of_dvd hw hd)).trans hscale)
  exact (show c * (N:ℝ) * a / Real.log N = c * (a:ℝ) * N / Real.log N by ring).trans_le hh

end Erdos287.Scheme10Mass
