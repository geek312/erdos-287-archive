import Erdos287PrimeTheory.Vendor.Medium
import Mathlib

/-!
# Additive prime sums at rational frequencies

From the merged `open-math-agents` proof of
`Erdos287.erdos_287.variants.prime_conjecture.R1.H1` (Apache-2.0).
The selected lemmas are the general finite exponential-sum bounds; their
intervals, denominators, and real frequency shifts are arbitrary.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Interval ComplexConjugate Topology
namespace Erdos287MajorArcs

/-- The error in approximating a complex weighted counting function by a constant density. -/
noncomputable def discrepancy (c : ℕ → ℂ) (density : ℂ) (t : ℝ) : ℂ :=
  (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - density * (t : ℂ)

/-- Abel summation compared directly with the continuous density. -/
theorem abel_difference (c : ℕ → ℂ) (density : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hder : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - density * (∫ t in Set.Ioc a b, f t) =
      f b * discrepancy c density b - f a * discrepancy c density a -
        ∫ t in Set.Ioc a b, f' t * discrepancy c density t := by
  have hdf : deriv f = f' := funext fun t => (hder t).deriv
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hd : Continuous (fun t : ℝ => density * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hcount : IntegrableOn (fun t => f' t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc c ha hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hlinear : IntegrableOn (fun t : ℝ => f' t * (density * (t : ℂ))) (Set.Ioc a b) :=
    (hc.mul hd).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun t : ℝ => density * f t) (Set.Ioc a b) :=
    (continuous_const.mul hcont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have habel := sum_mul_eq_sub_sub_integral_mul c ha hab
    (fun t _ => (hder t).differentiableAt) (hdf.symm ▸ hc.integrableOn_Icc)
  rw [hdf] at habel
  have hlinDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => density * (u : ℂ)) density t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul density
  have hprim (t : ℝ) : HasDerivAt (fun u : ℝ => f u * (density * (u : ℂ)))
      (f' t * (density * (t : ℂ)) + density * f t) t := by
    simpa only [add_comm, mul_comm] using! (hder t).fun_mul (hlinDeriv t)
  have hcontPrim : Continuous (fun t : ℝ => f' t * (density * (t : ℂ)) + density * f t) :=
    (hc.mul hd).add (continuous_const.mul hcont)
  have hlinearAbel :
      (∫ t in Set.Ioc a b, f' t * (density * (t : ℂ))) +
        density * (∫ t in Set.Ioc a b, f t) =
          f b * (density * (b : ℂ)) - f a * (density * (a : ℂ)) := by
    rw [← integral_const_mul, ← integral_add hlinear hconst, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
      (hcontPrim.intervalIntegrable a b)
  have hint : (∫ t in Set.Ioc a b, f' t * discrepancy c density t) =
      (∫ t in Set.Ioc a b, f' t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        (∫ t in Set.Ioc a b, f' t * (density * (t : ℂ))) := by
    simp only [discrepancy, mul_sub]
    exact integral_sub hcount hlinear
  rw [habel, hint]
  simp only [discrepancy, mul_sub]
  linear_combination -hlinearAbel

/-- A uniform counting discrepancy transfers to an oscillatory integral estimate. -/
theorem abel_difference_norm (c : ℕ → ℂ) (density : ℂ) {a b ε M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M) {f f' : ℝ → ℂ}
    (hder : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ 1) (hf' : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ M)
    (hD : ∀ t ∈ Set.Icc a b, ‖discrepancy c density t‖ ≤ ε) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) - density * (∫ t in Set.Ioc a b, f t)‖ ≤
      ε * (2 + M * (b - a)) := by
  have ha' : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb' : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖f t * discrepancy c density t‖ ≤ ε := by
    rw [norm_mul, ← one_mul ε]
    exact mul_le_mul (hf t ht) (hD t ht) (norm_nonneg _) zero_le_one
  have hint : ‖∫ t in Set.Ioc a b, f' t * discrepancy c density t‖ ≤ M * ε * (b - a) := by
    rw [← intervalIntegral.integral_of_le hab, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul]
    exact mul_le_mul (hf' t (Set.Ioc_subset_Icc_self ht))
      (hD t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _) hM
  rw [abel_difference c density ha hab hder hc]
  calc
    _ ≤ ‖f b * discrepancy c density b - f a * discrepancy c density a‖ +
        ‖∫ t in Set.Ioc a b, f' t * discrepancy c density t‖ := norm_sub_le _ _
    _ ≤ ε + ε + M * ε * (b - a) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (hbound b hb') (hbound a ha'))) hint
    _ = _ := by ring

/-- A phase of angular frequency `frequency`. -/
noncomputable def angularPhase (frequency t : ℝ) : ℂ :=
  Complex.exp (((frequency * t : ℝ) : ℂ) * Complex.I)

theorem norm_angularPhase (frequency t : ℝ) : ‖angularPhase frequency t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (frequency * t)

theorem exponential_discrepancy_bound (c : ℕ → ℂ) (density : ℂ) {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (frequency : ℝ)
    (hD : ∀ t ∈ Set.Icc a b, ‖discrepancy c density t‖ ≤ ε) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, angularPhase frequency k * c k) -
      density * (∫ t in Set.Ioc a b, angularPhase frequency t)‖ ≤ ε * (2 + |frequency| * (b - a)) := by
  have hf (t : ℝ) : HasDerivAt (angularPhase frequency)
      (angularPhase frequency t * ((frequency : ℂ) * Complex.I)) t := by
    have hmul : HasDerivAt (fun u : ℝ => frequency * u) frequency t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul frequency
    exact (hmul.ofReal_comp.mul_const Complex.I).cexp
  have hcont : Continuous (angularPhase frequency) :=
    continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  apply abel_difference_norm c density ha hab (abs_nonneg _) hf
    (hcont.mul continuous_const) _ _ hD
  · intro t _
    rw [norm_angularPhase]
  · intro t _
    rw [norm_mul, norm_angularPhase, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]

end Erdos287MajorArcs



open scoped BigOperators

namespace Erdos287MajorArcs

-- The two root-sum lemmas are from the merged reduction in PR 35862.
private theorem nthRoots_sum (n : ℕ) (hn : 0 < n) :
    (∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z) = if n = 1 then 1 else 0 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let z := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have himage : Polynomial.nthRootsFinset n (1:ℂ) = (Finset.range n).image (z ^ ·) := by
    ext x
    rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one hx
      exact ⟨i, Finset.mem_range.mpr hi, he⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  rw [himage, Finset.sum_image hz.injOn_pow]
  split_ifs with h
  · subst n
    simp
  · have H := geom_sum_mul z n
    rw [hz.pow_eq_one, sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (hz.ne_one (by omega)))

private theorem primitive_sum (n : ℕ) (hn : 0 < n) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) := by
  classical
  let f (k : ℕ) : ℂ := ∑ z ∈ primitiveRoots k ℂ, z
  let g (k : ℕ) : ℂ := if k = 1 then 1 else 0
  have hg (k : ℕ) (hk : 0 < k) : ∑ d ∈ k.divisors, f d = g k := by
    have h := nthRoots_sum k hk
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, Finset.sum_biUnion] at h
    · exact h
    · intro i hi j hj hij
      exact IsPrimitiveRoot.disjoint hij
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hg) n hn
  change f n = _
  rw [← hm, Finset.sum_eq_single (n,1)]
  · simp [g]
  · intro a ha hne
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hsnd : a.2 ≠ 1 := by
      intro h
      apply hne
      apply Prod.ext
      · simpa [h] using hprod
      · exact h
    simp [g, hsnd]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn.ne'⟩)).elim

/-- The full complex sum for any primitive additive phase. -/
theorem primitive_phase_sum {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : IsPrimitiveRoot z b) :
    (∑ r ∈ (Finset.range b).filter (fun r => Nat.Coprime r b), z ^ r) =
      (ArithmeticFunction.moebius b : ℂ) := by
  classical
  let : NeZero b := ⟨hb.ne'⟩
  have himage : primitiveRoots b ℂ =
      ((Finset.range b).filter (fun r => Nat.Coprime r b)).image (z ^ ·) := by
    ext x
    rw [mem_primitiveRoots hb, hz.isPrimitiveRoot_iff, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hc, hx⟩
      exact ⟨i, ⟨hi, hc⟩, hx⟩
    · rintro ⟨i, ⟨hi, hc⟩, hx⟩
      exact ⟨i, hi, hc, hx⟩
  have hsub : (↑((Finset.range b).filter (fun r => Nat.Coprime r b)) : Set ℕ) ⊆
      ↑(Finset.range b) := fun _ hm => Finset.mem_of_mem_filter _ hm
  simpa only [himage, Finset.sum_image (hz.injOn_pow.mono hsub)] using primitive_sum b hb

/-- The denominator of the phase with multiplier two is `b / gcd b 2`. -/
theorem doubled_frequency {a b : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b) :
    let d := Nat.gcd b 2
    let c := b / d
    let q := (2 / d) * a
    0 < c ∧ Nat.Coprime q c ∧ (q : ℝ) / c = 2 * a / b := by
  intro d c q
  have hdb : d ∣ b := Nat.gcd_dvd_left b 2
  have hd2 : d ∣ 2 := Nat.gcd_dvd_right b 2
  have hd : 0 < d := Nat.gcd_pos_of_pos_right b (by decide)
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hb hdb) hd
  have hdc : c * d = b := Nat.div_mul_cancel hdb
  have hdq : (2 / d) * d = 2 := Nat.div_mul_cancel hd2
  have hdiv : c ∣ b := ⟨d, hdc.symm⟩
  have hqc : Nat.Coprime (2 / d) c :=
    (Nat.coprime_div_gcd_div_gcd hd).symm
  refine ⟨hc, hqc.mul_left (hab.of_dvd_right hdiv), ?_⟩
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hdcR : (c : ℝ) * d = b := by exact_mod_cast hdc
  have hdqR : ((2 / d : ℕ) : ℝ) * d = 2 := by exact_mod_cast hdq
  rw [show (q : ℝ) = ((2 / d : ℕ) : ℝ) * a by simp [q] ]
  apply (div_eq_div_iff hcR hbR).2
  rw [← hdcR]
  linear_combination (a : ℝ) * c * hdqR

/-- Transport reduced-residue counting errors to the associated additive phase. -/
theorem primitive_phase_discrepancy {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : IsPrimitiveRoot z b)
    (s : Finset ℕ) (weight : ℕ → ℂ) (density : ℂ) (E : ℝ)
    (hE : ∀ r < b, Nat.Coprime r b →
      ‖(∑ n ∈ s.filter (fun n => n % b = r), weight n) - density‖ ≤ E) :
    ‖(∑ n ∈ s, z ^ n * weight n) - (ArithmeticFunction.moebius b : ℂ) * density‖ ≤
      ((Finset.range b).filter (fun r => Nat.Coprime r b)).card * E +
        ∑ n ∈ s.filter (fun n => ¬Nat.Coprime n b), ‖weight n‖ := by
  classical
  let R := (Finset.range b).filter (fun r => Nat.Coprime r b)
  let S := s.filter (fun n => Nat.Coprime n b)
  let T := s.filter (fun n => ¬Nat.Coprime n b)
  have hcop (n : ℕ) : Nat.Coprime (n % b) b ↔ Nat.Coprime n b := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  have hmap : ∀ n ∈ S, n % b ∈ R := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb),
      (hcop n).mpr (Finset.mem_filter.mp hn).2⟩
  have hphase (n : ℕ) : z ^ n = z ^ (n % b) := by
    calc
      _ = z ^ (n % b + b * (n / b)) := congrArg (z ^ ·) (Nat.mod_add_div n b).symm
      _ = _ := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have hfiber (r : ℕ) (hr : r ∈ R) : S.filter (fun n => n % b = r) = s.filter (fun n => n % b = r) := by
    ext n
    simp only [S, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hn, _, hmod⟩
      exact ⟨hn, hmod⟩
    · rintro ⟨hn, hmod⟩
      exact ⟨hn, (hcop n).mp (hmod.symm ▸ (Finset.mem_filter.mp hr).2), hmod⟩
  have hsum : (∑ n ∈ S, z ^ n * weight n) =
      ∑ r ∈ R, z ^ r * ∑ n ∈ s.filter (fun n => n % b = r), weight n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun n => z ^ n * weight n)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, ← hfiber r hr]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hphase, (Finset.mem_filter.mp hn).2]
  have hmain : (∑ r ∈ R, z ^ r * density) = (ArithmeticFunction.moebius b : ℂ) * density := by
    rw [← Finset.sum_mul]
    rw [primitive_phase_sum hb hz]
  have hpartition : (∑ n ∈ S, z ^ n * weight n) + (∑ n ∈ T, z ^ n * weight n) =
      ∑ n ∈ s, z ^ n * weight n := Finset.sum_filter_add_sum_filter_not _ _ _
  have hzNorm (n : ℕ) : ‖z ^ n‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hb.ne', one_pow]
  rw [← hpartition, hsum, ← hmain, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ R, E := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← mul_sub, norm_mul, hzNorm, one_mul]
        exact hE r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2
      _ = _ := by simp [R, nsmul_eq_mul]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
      rw [norm_mul, hzNorm, one_mul])

end Erdos287MajorArcs
namespace Erdos287MajorArcs
theorem prime_divisor_log_bound {b : ℕ} (hb : 0 < b) (s : Finset ℕ) :
    (∑ p ∈ s.filter (fun p => p.Prime ∧ ¬p.Coprime b), Real.log (p : ℝ)) ≤ Real.log b := by
  classical
  have hsub : s.filter (fun p => p.Prime ∧ ¬p.Coprime b) ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨_, hprime, hnot⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, by
      by_contra hndvd
      exact hnot (hprime.coprime_iff_not_dvd.mpr hndvd), hb.ne'⟩
  have hpositive (p : ℕ) (hp : p ∈ b.primeFactors) : (0 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ ≤ ∑ p ∈ b.primeFactors, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => Real.log_nonneg ?_
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    _ = Real.log (∏ p ∈ b.primeFactors, (p : ℝ)) :=
      (Real.log_prod fun p hp => (hpositive p hp).ne').symm
    _ ≤ _ := by
      apply Real.log_le_log (Finset.prod_pos hpositive)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)

end Erdos287MajorArcs


open MeasureTheory Set
open scoped BigOperators

namespace Erdos287MajorArcs

/-- A residue-class estimate on a real interval yields a uniform discrete-to-continuous
approximation for prime exponential sums centered at a primitive rational phase. -/
theorem prime_exponential_error {b : ℕ} (hb : 0 < b) {z : ℂ} (hz : IsPrimitiveRoot z b)
    {u v E : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hE : 0 ≤ E)
    (density : ℂ) (freq : ℝ)
    (hcount : ∀ t ∈ Set.Icc u v, ∀ r < b, Nat.Coprime r b →
      ‖(∑ p ∈ ((Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % b = r),
        (Real.log (p : ℝ) : ℂ)) - density * (t : ℂ)‖ ≤ E) :
    ‖(∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
        angularPhase freq p * (z ^ p * (Real.log (p : ℝ) : ℂ))) -
      (ArithmeticFunction.moebius b : ℂ) * density * (∫ x in Set.Ioc u v, angularPhase freq x)‖ ≤
        ((b : ℝ) * E + Real.log b) * (2 + |freq| * (v - u)) := by
  classical
  let c (p : ℕ) : ℂ := if p.Prime then z ^ p * (Real.log (p : ℝ) : ℂ) else 0
  have hD (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ‖discrepancy c ((ArithmeticFunction.moebius b : ℂ) * density) t‖ ≤ (b : ℝ) * E + Real.log b := by
    let s := (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime
    have h := primitive_phase_discrepancy hb hz s (fun p => (Real.log (p : ℝ) : ℂ))
      (density * (t : ℂ)) E (hcount t ht)
    have hsum : (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, c p) =
        ∑ p ∈ s, z ^ p * (Real.log (p : ℝ) : ℂ) := by
      simp only [s, c, Finset.sum_filter]
    have hbad : (∑ p ∈ s.filter (fun p => ¬p.Coprime b), ‖(Real.log (p : ℝ) : ℂ)‖) ≤ Real.log b := by
      have hsets : s.filter (fun p => ¬p.Coprime b) =
          (Finset.Icc 0 ⌊t⌋₊).filter (fun p => p.Prime ∧ ¬p.Coprime b) := by
        simp only [s, Finset.filter_filter]
      rw [hsets]
      refine le_trans ?_ (prime_divisor_log_bound hb (Finset.Icc 0 ⌊t⌋₊))
      apply Finset.sum_le_sum
      intro p hp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt.le)
    unfold discrepancy
    rw [hsum, mul_assoc]
    refine h.trans (add_le_add ?_ hbad)
    apply mul_le_mul_of_nonneg_right _ hE
    exact_mod_cast ((Finset.card_filter_le (Finset.range b) _).trans_eq (Finset.card_range b))
  have hsum : (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, angularPhase freq k * c k) =
      ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
        angularPhase freq p * (z ^ p * (Real.log (p : ℝ) : ℂ)) := by
    simp only [c, Finset.sum_filter, mul_ite, mul_zero]
  simpa only [hsum] using exponential_discrepancy_bound c _ hu huv freq hD

end Erdos287MajorArcs



open Filter MeasureTheory Set
open scoped Interval ComplexConjugate

namespace Erdos287MajorArcs

noncomputable def wave (a t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (a * t) : ℝ) : ℂ) * Complex.I)

theorem wave_add (a b t : ℝ) : wave (a + b) t = wave a t * wave b t := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_comm (a t : ℝ) : wave a t = wave t a := by
  unfold wave
  rw [mul_comm a t]

theorem wave_add_right (a t u : ℝ) : wave a (t + u) = wave a t * wave a u := by
  rw [wave_comm a (t + u), wave_add, wave_comm t a, wave_comm u a]

theorem wave_flip (a t : ℝ) : wave a (-t) = conj (wave a t) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem wave_re (a t : ℝ) : (wave a t).re = Real.cos (2 * Real.pi * (a * t)) :=
  Complex.exp_ofReal_mul_I_re _

theorem wave_norm (a t : ℝ) : ‖wave a t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_wave_left (t : ℝ) : Continuous (fun a => wave a t) := by
  unfold wave
  fun_prop

theorem continuous_wave_right (a : ℝ) : Continuous (wave a) := by
  unfold wave
  fun_prop

theorem continuous_wave_integral (d u v : ℝ) (huv : u ≤ v) :
    Continuous (fun t => ∫ x in Set.Icc u v, wave (d * x) t) := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => (1 : ℝ))
  · intro t
    exact ((continuous_wave_left t).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun x _ => (wave_norm _ _).le
  · exact continuous_const.intervalIntegrable u v
  · exact Eventually.of_forall fun x _ => continuous_wave_right _

theorem wave_integral_norm (d u v t : ℝ) (huv : u ≤ v) :
    ‖∫ x in Set.Icc u v, wave (d * x) t‖ ≤ v - u := by
  simpa only [Real.volume_real_Icc_of_le huv, one_mul] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc u v)
      (C := 1) measure_Icc_lt_top (fun x _ => (wave_norm (d * x) t).le))

end Erdos287MajorArcs


open Filter Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate

namespace Erdos287MajorArcs

theorem wave_pow (x t : ℝ) (k : ℕ) : (wave x t) ^ k = wave (k * x) t := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem wave_eq_angularPhase (x t : ℝ) : wave x t = angularPhase (2 * Real.pi * t) x := by
  unfold wave angularPhase
  congr 2
  ring

theorem primitive_wave_root {a b : ℕ} (hb : 0 < b) (ha : Nat.Coprime a b) :
    IsPrimitiveRoot (wave 1 ((a : ℝ) / b)) b := by
  have hroot : IsPrimitiveRoot (wave 1 (1 / (b : ℝ))) b := by
    have h : wave 1 (1 / (b : ℝ)) = Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) := by
      unfold wave
      congr 1
      push_cast
      ring
    rw [h]
    exact Complex.isPrimitiveRoot_exp b hb.ne'
  have h := hroot.pow_of_coprime a ha
  rw [wave_pow, mul_one] at h
  have he : wave (a : ℝ) (1 / (b : ℝ)) = wave 1 ((a : ℝ) / b) := by
    unfold wave
    congr 2
    ring
  rwa [he] at h

noncomputable def primeWave (s : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ s.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * wave p t

theorem continuous_primeWave (s : Finset ℕ) : Continuous (primeWave s) := by
  unfold primeWave
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_wave_right p)

/-- The major-arc model of one prime sum on an interval open at the left end. -/
theorem prime_wave_model {b n m : ℕ} (hb : 0 < b) {α : ℝ}
    (hz : IsPrimitiveRoot (wave 1 α) b) (hnm : n ≤ m)
    {E : ℝ} (hE : 0 ≤ E) (β : ℝ)
    (hc : ∀ t ∈ Set.Icc (n : ℝ) m, ∀ r < b, Nat.Coprime r b →
      ‖(∑ p ∈ ((Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % b = r),
        (Real.log (p : ℝ) : ℂ)) - (1 / (b.totient : ℂ)) * (t : ℂ)‖ ≤ E) :
    ‖primeWave (Finset.Ioc n m) (α + β) -
      (ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ) *
        (∫ x in Set.Icc (n : ℝ) m, wave x β)‖ ≤
      ((b : ℝ) * E + Real.log b) * (2 + |2 * Real.pi * β| * ((m : ℝ) - n)) := by
  have h := prime_exponential_error hb hz (u := (n : ℝ))
    (v := (m : ℝ)) (Nat.cast_nonneg _) (Nat.cast_le.mpr hnm) hE (1 / (b.totient : ℂ))
    (2 * Real.pi * β) hc
  have hsum : primeWave (Finset.Ioc n m) (α + β) =
      ∑ p ∈ (Finset.Ioc n m).filter Nat.Prime,
        angularPhase (2 * Real.pi * β) p * ((wave 1 α) ^ p * (Real.log (p : ℝ) : ℂ)) := by
    unfold primeWave
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wave_add_right, wave_pow, mul_one, ← wave_eq_angularPhase]
    ring
  rw [Nat.floor_natCast, Nat.floor_natCast, ← hsum] at h
  simp only [← wave_eq_angularPhase, ← integral_Icc_eq_integral_Ioc,
    div_eq_mul_inv, one_mul] at h
  simpa only [div_eq_mul_inv] using h

end Erdos287MajorArcs


open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate

namespace Erdos287MajorArcs

theorem wave_scale (d x t : ℝ) : wave x (d * t) = wave (d * x) t := by
  unfold wave
  congr 2
  ring

theorem primitive_negative_double {a b : ℕ} (hb : 0 < b) (ha : Nat.Coprime a b) :
    let c := b / Nat.gcd b 2
    0 < c ∧ IsPrimitiveRoot (wave 1 (-2 * ((a : ℝ) / b))) c := by
  intro c
  obtain ⟨hc, hcop, hvalue⟩ := doubled_frequency hb ha
  have h := primitive_wave_root hc hcop
  rw [hvalue, mul_div_assoc] at h
  refine ⟨hc, ?_⟩
  rw [show -2 * ((a : ℝ) / b) = -(2 * ((a : ℝ) / b)) by ring, wave_flip]
  exact h.map_of_injective (f := starRingEnd ℂ) star_injective

/-- The discrepancy on the closed upper prime interval differs by a single endpoint. -/
theorem primeWave_closed_error {n m : ℕ} (hnm : n ≤ m) (t : ℝ) :
    ‖primeWave (Finset.Icc n m) t - primeWave (Finset.Ioc n m) t‖ ≤ Real.log n := by
  classical
  have h := Finset.Icc_eq_cons_Ioc hnm
  have hsum : primeWave (Finset.Icc n m) t =
      (if n.Prime then (Real.log (n : ℝ) : ℂ) * wave n t else 0) +
        primeWave (Finset.Ioc n m) t := by
    unfold primeWave
    simp only [Finset.sum_filter]
    rw [h, Finset.sum_cons]
  rw [hsum, add_sub_cancel_right]
  split_ifs with hp
  · rw [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg]
    exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · rw [norm_zero]
    by_cases hn : n = 0
    · simp [hn]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

end Erdos287MajorArcs
namespace Erdos287MajorArcs
noncomputable def density (b : ℕ) : ℝ := (ArithmeticFunction.moebius b : ℝ) / b.totient

theorem abs_density_le_one {b : ℕ} (hb : 0 < b) : |density b| ≤ 1 := by
  unfold density
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b.totient)]
  have hφ : 1 ≤ (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb
  apply (div_le_iff₀ (by linarith)).mpr
  rw [one_mul]
  exact (show |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := b))).trans hφ

theorem complex_primeWeight {t E : ℝ} {b r : ℕ}
    (h : |primeWeight t b r - t / b.totient| ≤ E) :
    ‖(∑ p ∈ ((Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime).filter (fun p => p % b = r),
        (Real.log (p : ℝ) : ℂ)) - (1 / (b.totient : ℂ)) * (t : ℂ)‖ ≤ E := by
  have he : (1 / (b.totient : ℂ)) * (t : ℂ) = ((t / (b.totient : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

end Erdos287MajorArcs
end
