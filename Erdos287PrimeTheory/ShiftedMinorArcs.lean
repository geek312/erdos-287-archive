import Erdos287PrimeTheory.MinorArcApproximation
import Erdos287PrimeTheory.VinogradovParameters
import TauCeti.NumberTheory.CircleMethod.VaughanBound

/-! The unconditional dyadic minor-arc estimate and the variance of the
Fourier coefficients at all odd shifts. -/
open Finset Filter Real AddCircle
open scoped Classical ArithmeticFunction.vonMangoldt
namespace Erdos287PrimeTheory.ShiftedPairVariance
noncomputable section

private def primePrefix (n : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ (Ioc 0 n).filter Nat.Prime, (log a:ℂ)*TauCeti.expTwoPiI (a*t)

private theorem primePrefix_le (n : ℕ) (hn : 0<n) (t : ℝ) :
    ‖primePrefix n t‖ ≤ ‖∑ a ∈ Ioc 0 n, Λ a • TauCeti.expTwoPiI (a*t)‖+
      2*√n*log n := by
  let f (a : ℕ) : ℂ := Λ a • TauCeti.expTwoPiI (a*t)
  have good : primePrefix n t = ∑ a ∈ (Ioc 0 n).filter Nat.Prime, f a := by
    apply sum_congr rfl
    intro a ha
    have p := (mem_filter.mp ha).2
    simp [f,ArithmeticFunction.vonMangoldt_apply_prime p,Complex.real_smul]
  have split := sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime f
  have eq := eq_sub_of_add_eq split
  rw [good,eq]
  apply (norm_sub_le ..).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ a ∈ (Ioc 0 n).filter (fun a : ℕ => ¬a.Prime), Λ a := by
      apply (norm_sum_le ..).trans_eq
      exact sum_congr rfl fun a _ => by
        simp [f,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ = Chebyshev.psi n-Chebyshev.theta n := by
      simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private theorem highSum_prefix (N : ℕ) (hN : 0<N) (t : ℝ) :
    highSum N (t:Circle₁) = primePrefix (2*N) t - primePrefix (N-1) t := by
  let f (a : ℕ) : ℂ := if a.Prime then (log a:ℂ)*TauCeti.expTwoPiI (a*t) else 0
  have pref (n : ℕ) : primePrefix n t = ∑ a ∈ Ioc 0 n, f a := by
    simp [f,primePrefix,sum_filter]
  have phase (a : ℕ) : (fourier (a:ℤ) (t:Circle₁):ℂ) = TauCeti.expTwoPiI (a*t) := by
    rw [fourier_coe_apply,TauCeti.expTwoPiI_def]
    push_cast
    congr 1; ring
  have form : highSum N (t:Circle₁) = ∑ a ∈ Icc N (2*N), f a := by
    change (∑ a ∈ (Icc N (2*N)).filter Nat.Prime, (log a:ℂ)*fourier (a:ℤ) (t:Circle₁)) = _
    simp only [phase,sum_filter,f]
  rw [form,pref,pref,eq_sub_iff_add_eq,add_comm]
  have ic : Icc N (2*N) = Ioc (N-1) (2*N) := by ext i; simp; omega
  rw [ic]
  exact sum_Ioc_consecutive f (by omega) (by omega)

theorem eventually_minor_arc_prime_sum (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∉ majorArcs N (2*(A+3)+2),
      ‖highSum N x‖ ≤ 4016*N/(log N)^A := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have power := ht.eventually ((isLittleO_log_rpow_rpow_atTop (A+1:ℕ)
    (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one)
  filter_upwards [Vinogradov.eventually_envelope A,minor_arc_approximation (2*(A+3)),
    power,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,eventually_ge_atTop (3:ℕ)]
    with N hu approx hp hL hN
  obtain ⟨u,hu,env⟩ := hu
  intro x hx
  obtain ⟨t,a,q,rfl,qp,gcd,qlo,qhi,close⟩ := approx x hx
  have g : Int.gcd a (q:ℤ)=1 := by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using gcd.gcd_eq_one
  change 1≤log (N:ℝ) at hL
  have lp : 0<log N := by linarith
  have small : (log N)^(A+1)≤√(N:ℝ) := by
    change ‖(log N)^((A+1:ℕ):ℝ)‖≤1*‖(N:ℝ)^(1/2:ℝ)‖ at hp
    rwa [Real.rpow_natCast,←Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg lp.le _),abs_of_nonneg (Real.sqrt_nonneg _),one_mul] at hp
  have pre (n : ℕ) (hn : 0<n) (nb : n≤2*N) :
      ‖primePrefix n t‖ ≤ 2008*N/(log N)^A := by
    have v := TauCeti.norm_sum_vonMangoldt_smul_expTwoPiI_le qp g close hu hu n
    have w := env n q hn nb qlo qhi
    change _ ≤ Vinogradov.envelope n q u at v
    have nreal : (n:ℝ)≤2*N := by exact_mod_cast nb
    have sn : √(n:ℝ)≤2*√(N:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
      linarith only [nreal,show (0:ℝ)≤N by positivity]
    have ln : log n ≤ 2*log N := by
      have h := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast hn)
        (nreal.trans (show 2*(N:ℝ)≤(N:ℝ)^2 by nlinarith [show (3:ℝ)≤N by exact_mod_cast hN]))
      simpa [Real.log_pow] using h
    have er : 2*√(n:ℝ)*log n ≤ 8*N/(log N)^A := by
      apply (le_div_iff₀ (pow_pos lp _)).mpr
      calc _ ≤ 2*(2*√(N:ℝ))*(2*log N)*(log N)^A := by gcongr
           _ = 8*√(N:ℝ)*(log N)^(A+1) := by rw [pow_succ]; ring
           _ ≤ 8*√(N:ℝ)*√(N:ℝ) := by gcongr
           _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg N)]
    apply (primePrefix_le n hn t).trans
    exact (add_le_add (v.trans w) er).trans_eq (by ring)
  rw [highSum_prefix _ (by omega)]
  exact (norm_sub_le ..).trans ((add_le_add (pre (2*N) (by omega) le_rfl)
    (pre (N-1) (by omega) (by omega))).trans_eq (by ring))

private theorem highSum_trivial (N : ℕ) (x : Circle₁) : ‖highSum N x‖ ≤ (3*(N:ℝ)+1)*(2*N) := by
  change ‖∑ p ∈ highPrimes N, (log p:ℂ)*fourier (p:ℤ) x‖ ≤ _
  have hc : (highPrimes N).card ≤ 2*N+1 := by
    apply (card_le_card (filter_subset ..)).trans
    simp [Nat.card_Icc]
  calc
    _ ≤ ∑ p ∈ highPrimes N, ‖(log p:ℂ)*fourier (p:ℤ) x‖ := norm_sum_le .. 
    _ ≤ ∑ _p ∈ highPrimes N, (2*(N:ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨interval,pr⟩ := mem_filter.mp hp
      have leN : (p:ℝ) ≤ 2*N := by exact_mod_cast (mem_Icc.mp interval).2
      have l0 : 0≤log p := log_nonneg (by exact_mod_cast pr.one_le)
      have hl := log_le_sub_one_of_pos (show (0:ℝ)<p by exact_mod_cast pr.pos)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l0,
        show ‖fourier (p:ℤ) x‖=1 from Circle.norm_coe _,mul_one]
      linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast (show (highPrimes N).card ≤ 3*N+1 by omega)

/-- A constant uniform in every N ≥ 16, for any positive real saving exponent. -/
theorem vinogradov_dyadic_minor_arcs (A : ℝ) (_hA : 0<A) :
    ∃ B : ℕ, 0<B ∧ ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 16≤N → ∀ x ∉ majorArcs N B,
      ‖highSum N x‖ ≤ C*N/(log N)^A := by
  let k := ⌈A⌉₊
  obtain ⟨n₀,late⟩ := eventually_atTop.mp (eventually_minor_arc_prime_sum k)
  let T : ℝ := max (n₀:ℝ) 16
  let C : ℝ := max 4016 (8*T^(k+1))
  have c0 : 0<C := (by norm_num : (0:ℝ)<4016).trans_le (le_max_left ..)
  refine ⟨2*(k+3)+2,by omega,C,c0,?_⟩
  intro N hN x hx
  have N16 : (16:ℝ)≤N := by exact_mod_cast hN
  have Np : (0:ℝ)<N := by linarith
  have L : 1≤log N := (Real.le_log_iff_exp_le Np).mpr (by linarith [Real.exp_one_lt_three])
  have Lp : 0<log N := by linarith
  have hk : (log N)^A ≤ (log N)^k := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le L (Nat.le_ceil A)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos Lp A)).mpr
  apply (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
  by_cases big : n₀ ≤ N
  · have b := (le_div_iff₀ (pow_pos Lp k)).mp (late N big x hx)
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_left ..) Np.le)
  · have nt : (N:ℝ)≤T := (by exact_mod_cast (show N≤n₀ by omega) : (N:ℝ)≤n₀).trans (le_max_left ..)
    have Lt := (log_le_sub_one_of_pos Np).trans (by linarith only [nt] : (N:ℝ)-1≤T)
    calc _ ≤ (4*(N:ℝ))*(2*T)*T^k := by
           apply mul_le_mul ((highSum_trivial N x).trans (by gcongr; linarith)) (pow_le_pow_left₀ Lp.le Lt k)
             (by positivity) (by have := nt.trans_lt' Np; positivity)
         _ = (8*T^(k+1))*N := by rw [pow_succ]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) Np.le

theorem dyadic_odd_shift_variance (A : ℕ) : ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑' m : ℤ, ‖(W_shift N (2*m-1):ℂ)-MajorArcMainTerm N (majorArcs N B) (2*m-1)‖^2)
      ≤ (4016:ℝ)^2*N^3/(log N)^A := by
  refine ⟨2*((A+2)+3)+2,?_⟩
  filter_upwards [eventually_minor_arc_prime_sum (A+2),(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with N bound hL
  exact variance_of_minor_arc_bound N _ A hL (by norm_num : (0:ℝ)≤4016) bound

/-- Every positive real logarithmic saving is available with a corresponding
major-arc cutoff. The sum includes all odd positive and negative shifts. -/
theorem dyadic_lavrik_vinogradov_variance (A : ℝ) (_hA : 0<A) :
    ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
      (∑' m : ℤ, ‖(W_shift N (2*m-1):ℂ)-MajorArcMainTerm N (majorArcs N B) (2*m-1)‖^2)
        ≤ (4016:ℝ)^2*N^3/(log N)^A := by
  obtain ⟨B,H⟩ := dyadic_odd_shift_variance ⌈A⌉₊
  refine ⟨B,?_⟩
  filter_upwards [H,(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with N h hL
  change 1≤log (N:ℝ) at hL
  apply h.trans
  apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) A)
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil A)

end
end Erdos287PrimeTheory.ShiftedPairVariance