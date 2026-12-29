import Erdos287.Scheme3EnvelopeAndPrimePowers
import Erdos287PrimeTheory.ShiftedWindow
import Erdos287PrimeTheory.Sieve.TenthCount

/-!
# From an average over odd shifts to unit gaps in the upper interval

Every pair p = 2q + h with h positive and p, q prime in the indicated
dyadic ranges forces a unit gap between 2q and p. For fixed h, one gap
can account for at most h different pairs. This consequence of the
shift average does not require control at any prescribed shift.
-/

namespace Erdos287.ShiftedParity
open Finset Filter Real Scheme2 Scheme3 Erdos287PrimeTheory.ShiftedPairVariance
open scoped Classical

/-- A unit step can occur strictly between the excluded endpoints only.
The lower endpoint of the step is counted here. -/
theorem step_of_pair {A : Finset ℕ} (hA : IsExceptionalSet A)
    {N p q : ℕ} (large : 200 ≤ A.max' hA.nonempty)
    (scale : A.max' hA.nonempty / 2 = N)
    (hp : p ∈ highPrimes N) (hq : q ∈ lowPrimes N) (pos : 2*q < p) :
    ∃ m ∈ highUnitStepFinset A hA.nonempty, 2*q < m ∧ m ≤ p := by
  obtain ⟨h₁, pp⟩ := mem_filter.mp hp
  obtain ⟨h₂, pq⟩ := mem_filter.mp hq
  obtain ⟨np, upper⟩ := mem_Icc.mp h₁
  obtain ⟨nq, qn⟩ := mem_Ioc.mp h₂
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨m,step,lo,hi⟩ := exists_unit_step_of_two_scale_primes hA large
    (u:=q) (v:=k+1) (by omega) (by omega) (by omega)
    ⟨q,pq,le_rfl,by omega⟩ ⟨p,pp,by omega,by omega⟩
  have bad : 2*q ∉ A := by
    have B : BThreshold 4 = 25 := by decide
    exact fun hm => prime_multiple_excluded hA (C:=4) pq (by decide) (by omega)
      (by omega) (2*q) hm (dvd_mul_left _ _)
  have ne : m ≠ 2*q := fun eq => bad (eq ▸ (mem_filter.mp step).1)
  exact ⟨m,mem_filter.mpr ⟨step,by omega⟩,by omega,by omega⟩

/-- Fixed-shift multiplicity bound. The pair is reconstructed from the
step m and the offset p-m, which lies in [0,h). -/
theorem pair_count_le {A : Finset ℕ} (hA : IsExceptionalSet A) {N h : ℕ}
    (large : 200 ≤ A.max' hA.nonempty) (scale : A.max' hA.nonempty / 2 = N)
    (pos : 0 < h) :
    pairCount N h ≤ highUnitSteps A hA.nonempty * h := by
  let T := highUnitStepFinset A hA.nonempty
  let recover (a : ℕ × ℕ) : ℕ × ℕ := (a.1+a.2,(a.1+a.2-h)/2)
  have sub : ((highPrimes N ×ˢ lowPrimes N).filter
      (fun u => (u.1 : ℤ) - 2 * (u.2 : ℤ) = h)) ⊆ (T ×ˢ range h).image recover := by
    rintro ⟨p,q⟩ mem
    obtain ⟨both,diff⟩ := mem_filter.mp mem
    obtain ⟨hp,hq⟩ := mem_product.mp both
    change (p:ℤ) - 2*(q:ℤ) = h at diff
    obtain ⟨m,hm,lo,hi⟩ := step_of_pair hA large scale hp hq (by omega)
    refine mem_image.mpr ⟨(m,p-m),mem_product.mpr ⟨hm,mem_range.mpr ?_⟩,?_⟩
    · change p-m < h
      omega
    · dsimp [recover]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  simpa only [pairCount,card_product,card_range,T,highUnitSteps] using
    (card_le_card sub).trans card_image_le

/-- If p = 2q + h and the cofactor a is at most C, bounded cofactors
cannot turn a small non-unit shift into adjacent multiples. -/
theorem bounded_multiplier_obstruction {p q h a b C : ℤ}
    (hp : p - 2*q = h) (ha : 1 ≤ a) (cap : a ≤ C)
    (small : C * |h| + 1 < q) (adj : |a*p-b*q| = 1) :
    b = 2*a ∧ a = 1 ∧ |h| = 1 := by
  have hq : 0 < q := by linarith [mul_nonneg (show 0 ≤ C by omega) (abs_nonneg h)]
  have bound : |(2*a-b)*q| < q := by
    rw [show (2*a-b)*q = (a*p-b*q)-a*h by rw [← hp]; ring]
    apply lt_of_le_of_lt (abs_sub _ _) _
    rw [adj, abs_mul, abs_of_pos (show 0 < a by omega)]
    linarith [mul_le_mul_of_nonneg_right cap (abs_nonneg h)]
  have eq : b = 2*a := by
    by_contra ne
    rw [abs_mul,abs_of_pos hq] at bound
    have lo : 1 ≤ |2*a-b| := by
      have hl := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
      omega
    linarith [mul_le_mul_of_nonneg_right lo hq.le]
  rw [eq,show a*p-2*a*q = a*h by rw [← hp]; ring,abs_mul,
    abs_of_pos (show 0 < a by omega)] at adj
  have hh : 1 ≤ |h| := by
    by_contra! hzero
    rw [show |h| = 0 by have := abs_nonneg h; omega, mul_zero] at adj
    omega
  have ea : a = 1 := by nlinarith
  exact ⟨eq,ea,by simpa [ea] using adj⟩

/-- A prescribed shift may be exceptional. The first #E+1 odd positive
shifts always include one outside E. -/
theorem some_odd_outside (E : Finset ℤ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 2*E.card+1 ∧ Odd (h:ℤ) ∧ (h:ℤ) ∉ E := by
  by_contra no
  let f : ℕ → ℤ := fun i => 2*(i:ℤ)+1
  have sub : (range (E.card+1)).image f ⊆ E := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    have hi' := mem_range.mp hi
    by_contra bad
    apply no
    refine ⟨2*i+1, by omega, by omega, ⟨i,by push_cast;ring⟩, ?_⟩
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,f] using bad
  have h := card_le_card sub
  have inj : Function.Injective f := by intro a b he; dsimp [f] at he; omega
  rw [card_image_of_injective _ inj,card_range] at h
  omega

private noncomputable def K : ℝ := 2*(144*4016^2)+1

/-- A small positive shift with many pairs. The upper bound on h is
written after multiplying by the power of the logarithm. -/
theorem many_close_pairs (D : ℝ) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∃ h : ℕ, 0 < h ∧ Odd h ∧
      (h:ℝ) * (log N)^D ≤ (2*(144*4016^2)+1:ℝ)*N ∧
      (N:ℝ)/32 ≤ (pairCount N h : ℝ) * (log N)^2 := by
  have ntop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ltop := Real.tendsto_log_atTop.comp ntop
  have dtop := (tendsto_rpow_atTop hD).comp ltop
  have tiny := (isLittleO_log_rpow_rpow_atTop D one_pos).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [dyadic_almost_all_odd_shifts D hD,ntop.eventually tiny,
    dtop.eventually_ge_atTop (4*K),ltop.eventually_ge_atTop 1] with N est low high hl
  let P := (log (N:ℝ))^D
  change 1 ≤ log (N:ℝ) at hl
  change 4*K ≤ P at high
  have pk : 0 < K := by norm_num [K]
  have pp : 0 < P := by linarith only [high,pk]
  have small : P ≤ N := by
    change ‖P‖ ≤ 1 * ‖(N:ℝ)^(1:ℝ)‖ at low
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos pp,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),one_mul] using low
  obtain ⟨E,card,good⟩ := est
  obtain ⟨h,pos,cap,odd,ne⟩ := some_odd_outside E
  have coeff : (E.card:ℝ)*P ≤ (144*4016^2:ℝ)*N := (le_div_iff₀ pp).mp card
  have bound : (h:ℝ)*P ≤ K*N := by
    have c : (h:ℝ) ≤ 2*(E.card:ℝ)+1 := by exact_mod_cast cap
    unfold K
    linarith only [mul_le_mul_of_nonneg_right c pp.le,coeff,small]
  have center : |((h:ℤ):ℝ)| ≤ (N:ℝ)/4 := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg h)]
    apply le_of_mul_le_mul_right _ pk
    linarith only [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) h),bound]
  have estimate := (good (h:ℤ) odd center ne).2
  refine ⟨h,pos,by exact_mod_cast odd,bound,?_⟩
  have lp : 0 < log (N:ℝ) := by linarith
  have lower := (div_le_iff₀ (pow_pos lp 2)).mp estimate
  refine le_trans ?_ lower
  linarith only [mul_le_mul_of_nonneg_right Erdos287PrimeTheory.RoughSieve.twin_constant_lower
    (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]

/-- Every fixed power of the logarithm is eventually a lower bound for
the number of unit gaps above two fifths of the maximum denominator. -/
theorem high_steps_dominate_log_powers (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ M : ℕ in atTop, ∀ (A : Finset ℕ) (hA : IsExceptionalSet A),
      A.max' hA.nonempty = M → (log M)^B ≤ (highUnitSteps A hA.nonempty:ℝ) := by
  have ltop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N₀,ready⟩ := eventually_atTop.mp ((many_close_pairs (B+3) (by linarith)).and
    (ltop.eventually_ge_atTop (32*K*(2:ℝ)^B)))
  filter_upwards [eventually_ge_atTop (2*N₀+200)] with M big
  intro A hA hm
  let N := M/2
  have nlarge : 3 ≤ N := by dsimp [N]; omega
  obtain ⟨⟨h,pos,_,size,count⟩,wide⟩ := ready N (by dsimp [N]; omega)
  let H : ℝ := highUnitSteps A hA.nonempty
  let L := log (N:ℝ)
  change 32*K*(2:ℝ)^B ≤ L at wide
  change (h:ℝ)*L^(B+3) ≤ K*N at size
  have lp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0 ≤ H := Nat.cast_nonneg _
  have kp : 0 < K := by norm_num [K]
  have mult : (pairCount N h:ℝ) ≤ H*h := by
    dsimp [H]
    exact_mod_cast pair_count_le hA (by omega) (N:=N) (by rw [hm]) pos
  have hl : (N:ℝ)/32 ≤ H*h*L^2 :=
    count.trans (mul_le_mul_of_nonneg_right mult (sq_nonneg L))
  have hL : L^(B+2) = L^B * L^2 := by
    rw [Real.rpow_add lp]
    norm_num
  have hL' : L^(B+3) = L^(B+2)*L := by
    rw [show B+3 = B+2+1 by ring,Real.rpow_add lp,Real.rpow_one]
  have compare : ((2:ℝ)^B * L^B) * (K*N) ≤ H*(K*N) := by
    calc
      _ = (N:ℝ)/32 * L^B * (32*K*2^B) := by ring
      _ ≤ (N:ℝ)/32 * L^B * L := mul_le_mul_of_nonneg_left wide (by positivity)
      _ ≤ H*h*L^2 * L^B * L := by gcongr
      _ = H*((h:ℝ)*L^(B+3)) := by rw [hL',hL];ring
      _ ≤ H*(K*N) := mul_le_mul_of_nonneg_left size hp
  have mpos : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have msmall : M ≤ N^2 := by
    have e : M ≤ 2*N+1 := by dsimp [N];omega
    nlinarith
  have small : log (M:ℝ) ≤ 2*L := by
    have le := Real.log_le_log mpos (show (M:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast msmall)
    rw [Real.log_pow] at le
    norm_num at le
    exact le
  have mnon : 0 ≤ log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  refine (Real.rpow_le_rpow mnon small hB).trans ?_
  rw [Real.mul_rpow (by norm_num) lp.le]
  exact le_of_mul_le_mul_right compare (mul_pos kp np)

/-- No external short-interval hypothesis is needed for the logarithmic
gain in the harmonic upper envelope. -/
theorem ratio_gain_log_powers (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ M : ℕ in atTop, ∀ (A : Finset ℕ) (hA : IsExceptionalSet A),
      A.max' hA.nonempty = M →
      (M:ℝ)/A.card < 2*exp 2/(exp 2-1) - (log M)^B/(7*(M:ℝ))/(exp 2-1) := by
  have ltop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [high_steps_dominate_log_powers (B+1) (by linarith),
    ltop.eventually_ge_atTop 113,eventually_ge_atTop (1000:ℕ)] with M steps wide large
  intro A hA hm
  change 113 ≤ log (M:ℝ) at wide
  have h := steps A hA hm
  rw [Real.rpow_add (by linarith : 0 < log (M:ℝ)), Real.rpow_one] at h
  have one := Real.one_le_rpow (by linarith : 1 ≤ log (M:ℝ)) hB
  have gain : (log (M:ℝ))^B ≤ (highUnitSteps A hA.nonempty:ℝ) - 112 := by
    linarith only [h,one,mul_le_mul_of_nonneg_left wide (show 0 ≤ (log (M:ℝ))^B by linarith)]
  have hU : 112 ≤ highUnitSteps A hA.nonempty := by
    exact_mod_cast (show (112:ℝ) ≤ highUnitSteps A hA.nonempty by linarith only [one,gain])
  have strict := ratio_lt_harmonic_limit_sub_of_highUnitSteps hA (by omega) hU
  dsimp only at strict
  rw [hm] at strict
  exact strict.trans_le (sub_le_sub_left (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right gain (by positivity))
    (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).le)) _)

end Erdos287.ShiftedParity
