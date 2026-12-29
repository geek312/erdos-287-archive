import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! Fourier coefficients for the two specified dyadic prime intervals.
The major-arc term below is the actual restricted Fourier coefficient. -/

open Finset MeasureTheory AddCircle
open scoped BigOperators Topology ComplexConjugate Classical

namespace Erdos287PrimeTheory.ShiftedPairVariance
noncomputable section

abbrev Circle₁ := AddCircle (1 : ℝ)
local notation "μ" => (@haarAddCircle 1 inferInstance)

def highPrimes (N : ℕ) := (Icc N (2*N)).filter Nat.Prime
def lowPrimes (N : ℕ) := (Ioc (N/2) N).filter Nat.Prime

def W_shift (N : ℕ) (h : ℤ) : ℝ :=
  ∑ p ∈ highPrimes N, ∑ q ∈ lowPrimes N,
    if (p:ℤ) - 2*(q:ℤ) = h then Real.log p * Real.log q else 0

private def poly {ι : Type*} (s : Finset ι) (k : ι → ℤ) (a : ι → ℂ) (x : Circle₁) : ℂ :=
  ∑ i ∈ s, a i * fourier (k i) x

private theorem continuous_poly {ι : Type*} (s : Finset ι) (k : ι → ℤ) (a : ι → ℂ) :
    Continuous (poly s k a) := by
  unfold poly
  fun_prop

private theorem int_cont {f : Circle₁ → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem poly_coeff {ι : Type*} (s : Finset ι) (k : ι → ℤ) (a : ι → ℂ) (h : ℤ) :
    fourierCoeff (poly s k a) h = ∑ i ∈ s, if k i = h then a i else 0 := by
  let f := fun i (x : Circle₁) => a i * fourier (k i) x
  have heq : poly s k a = ∑ i ∈ s, f i := by ext x; simp [poly,f]
  rw [heq, fourierCoeff.sum s f (fun i _ => int_cont (continuous_const.mul (fourier _).continuous))]
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  dsimp only [f]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases hi : k i = h
  · simp [hi]
  · simp [hi]

def highSum (N : ℕ) := poly (highPrimes N) (fun p => (p : ℤ)) (fun p => (Real.log p : ℂ))
def lowSum (N : ℕ) := poly (lowPrimes N) (fun q => -2*(q:ℤ)) (fun q => (Real.log q : ℂ))

theorem continuous_product (N : ℕ) :
    Continuous (fun x => highSum N x * lowSum N x) :=
  (continuous_poly ..).mul (continuous_poly ..)

theorem shift_fourierCoeff (N : ℕ) (h : ℤ) :
    fourierCoeff (fun x => highSum N x * lowSum N x) h = (W_shift N h : ℂ) := by
  let pairs := (highPrimes N) ×ˢ (lowPrimes N)
  let k := fun u : ℕ × ℕ => (u.1:ℤ) - 2*(u.2:ℤ)
  let a := fun u : ℕ × ℕ => (Real.log u.1:ℂ)*(Real.log u.2:ℂ)
  have prod : (fun x => highSum N x * lowSum N x) = poly pairs k a := by
    funext x
    unfold highSum lowSum poly
    simp only [pairs, sum_product, sum_mul, mul_sum, k, a]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    rw [show (p:ℤ) - 2*(q:ℤ) = p + (-2*(q:ℤ)) by ring, fourier_add]
    ring
  rw [prod, poly_coeff]
  simp only [pairs, sum_product, W_shift, Complex.ofReal_sum, k, a]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  split <;> simp_all

private theorem parseval {f : Circle₁ → ℂ} (hf : MemLp f 2 μ) :
    HasSum (fun h => ‖fourierCoeff f h‖^2) (∫ x, ‖f x‖^2 ∂μ) := by
  have e := fourierCoeff_congr_ae hf.coeFn_toLp
  have v := hasSum_sq_fourierCoeff hf.toLp
  rw [e] at v
  convert v using 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private theorem memLp_cont {f : Circle₁ → ℂ} (hf : Continuous f) : MemLp f 2 μ :=
  ContinuousMap.memLp (p:=2) μ ℂ (⟨f,hf⟩ : C(Circle₁,ℂ))

/-- Exact Parseval mass, with all the frequencies −2q distinct. -/
theorem lowSum_energy (N : ℕ) :
    (∫ x, ‖lowSum N x‖^2 ∂μ) = ∑ q ∈ lowPrimes N, (Real.log q)^2 := by
  let k := fun q : ℕ => -2*(q:ℤ)
  have inj : Function.Injective k := by intro u v hv; dsimp [k] at hv; omega
  let s := lowPrimes N
  have H := (parseval (memLp_cont (continuous_poly s k (fun q => (Real.log q:ℂ))))).tsum_eq
  change (∫ x, ‖poly s k (fun q => (Real.log q:ℂ)) x‖^2 ∂μ) = _
  rw [← H, tsum_eq_sum (s := s.image k)]
  · rw [Finset.sum_image (fun _ _ _ _ he => inj he)]
    apply sum_congr rfl
    intro q hq
    rw [poly_coeff, Finset.sum_eq_single q]
    · rw [if_pos (show k q = k q by rfl), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro b _ hb
      exact if_neg (fun he => hb (inj he))
    · simp [hq]
  · intro h hh
    rw [poly_coeff, Finset.sum_eq_zero]
    · simp
    · intro q hq
      exact if_neg (fun he => hh (mem_image.mpr ⟨q,hq,he⟩))

theorem lowSum_energy_le (N : ℕ) :
    (∫ x, ‖lowSum N x‖^2 ∂μ) ≤ (N:ℝ)*(Real.log N)^2 := by
  rw [lowSum_energy]
  have card : (lowPrimes N).card ≤ N := (card_filter_le ..).trans (by simp)
  calc
    _ ≤ ∑ _q ∈ lowPrimes N, (Real.log N)^2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hb,hp⟩ := mem_filter.mp hq
      have hlo := hp.one_le
      have qN := (mem_Ioc.mp hb).2
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<q) (show (q:ℝ) ≤ N by exact_mod_cast qN)
      exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hlo)) hlog 2
    _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (show ((lowPrimes N).card:ℝ)≤N by exact_mod_cast card) (sq_nonneg (Real.log N))

/-- The actual major-arc coefficient, for any prescribed measurable arc set. -/
def MajorArcMainTerm (N : ℕ) (A : Set Circle₁) (h : ℤ) : ℂ :=
  fourierCoeff (A.indicator (fun x => highSum N x * lowSum N x)) h

private theorem minor_coeff (N : ℕ) {A : Set Circle₁} (hA : MeasurableSet A) (h : ℤ) :
    fourierCoeff (Aᶜ.indicator (fun x => highSum N x * lowSum N x)) h =
      (W_shift N h:ℂ) - MajorArcMainTerm N A h := by
  let f := fun x => highSum N x * lowSum N x
  have hi : Integrable f μ := int_cont (continuous_product _)
  have point : A.indicator f + Aᶜ.indicator f = f := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have e := congrFun (fourierCoeff.add (hi.indicator hA) (hi.indicator hA.compl)) h
  rw [point] at e
  change fourierCoeff f h = fourierCoeff (A.indicator f) h + fourierCoeff (Aᶜ.indicator f) h at e
  rw [shift_fourierCoeff] at e
  change _ = _ - fourierCoeff (A.indicator f) h
  linear_combination -e

/-- Bessel's bound on all odd shifts by a uniform bound for the first prime
sum on the minor arcs. The second prime sum contributes its dyadic energy. -/
theorem odd_shift_variance_le (N : ℕ) {A : Set Circle₁} (hA : MeasurableSet A)
    {K : ℝ} (_hK : 0 ≤ K) (bound : ∀ x ∉ A, ‖highSum N x‖ ≤ K) :
    (∑' m : ℤ, ‖(W_shift N (2*m-1):ℂ) - MajorArcMainTerm N A (2*m-1)‖^2)
      ≤ K^2 * ((N:ℝ)*(Real.log N)^2) := by
  let f := Aᶜ.indicator (fun x => highSum N x * lowSum N x)
  have hf : MemLp f 2 μ := (memLp_cont (continuous_product N)).indicator hA.compl
  have hp := parseval hf
  have heq : ∀ h, fourierCoeff f h = (W_shift N h:ℂ) - MajorArcMainTerm N A h := minor_coeff N hA
  simp_rw [← heq]
  have inj : Function.Injective (fun m : ℤ => 2*m-1) := by intro u v h; dsimp at h; omega
  have hsum := tsum_comp_le_tsum_of_inj hp.summable (fun h => sq_nonneg _) inj
  refine hsum.trans (hp.tsum_eq.le.trans ?_)
  have lo : MemLp (lowSum N) 2 μ := memLp_cont (continuous_poly ..)
  calc
    _ ≤ ∫ x, K^2 * ‖lowSum N x‖^2 ∂μ := by
      apply integral_mono (hf.integrable_norm_pow' (p:=2)) ((lo.integrable_norm_pow' (p:=2)).const_mul _)
      intro x
      by_cases hx : x ∈ A
      · simp [f,hx]; positivity
      · simp only [f, Set.indicator_of_mem (Set.mem_compl hx), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound x hx) 2) (sq_nonneg _)
    _ = K^2 * ∫ x, ‖lowSum N x‖^2 ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (lowSum_energy_le N) (sq_nonneg _)

/-- Rational arcs on the circle; the arc centered at zero crosses the seam. -/
def majorArcs (N B : ℕ) : Set Circle₁ :=
  ⋃ b ∈ Icc 1 ⌊(Real.log N)^B⌋₊, ⋃ a ∈ (Icc 0 b).filter (fun a => a.Coprime b),
    Metric.closedBall (((a:ℝ)/b : ℝ) : Circle₁) ((Real.log N)^B / N)

theorem measurable_majorArcs (N B : ℕ) : MeasurableSet (majorArcs N B) := by
  unfold majorArcs
  exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet

/-- A logarithmic saving of order A+2 on the minor arcs suffices for
the requested order A in the square mean. -/
theorem variance_of_minor_arc_bound (N B A : ℕ) (hL : 1 ≤ Real.log N)
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x ∉ majorArcs N B, ‖highSum N x‖ ≤ C*N/(Real.log N)^(A+2)) :
    (∑' m : ℤ, ‖(W_shift N (2*m-1):ℂ) - MajorArcMainTerm N (majorArcs N B) (2*m-1)‖^2)
       ≤ C^2*(N:ℝ)^3/(Real.log N)^A := by
  have lp : 0 < Real.log N := by linarith
  apply (odd_shift_variance_le N (measurable_majorArcs N B) (by positivity) bound).trans
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (Real.log N)^2 * (Real.log N)^A ≤ ((Real.log N)^(A+2))^2 := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hL (by omega)
  nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ C^2*(N:ℝ)^3 by positivity)]

/-- Count the genuine pairs from a positive logarithmically weighted count. -/
def pairCount (N : ℕ) (h : ℤ) : ℕ :=
  (((highPrimes N) ×ˢ (lowPrimes N)).filter (fun u => (u.1:ℤ)-2*(u.2:ℤ)=h)).card

theorem W_shift_le_pairCount {N : ℕ} (hN : 2 ≤ N) (h : ℤ) :
    W_shift N h ≤ (pairCount N h:ℝ)*(2*(Real.log N)^2) := by
  let s := (highPrimes N) ×ˢ (lowPrimes N)
  let good := fun u : ℕ × ℕ => (u.1:ℤ)-2*(u.2:ℤ)=h
  have expr : W_shift N h = ∑ u ∈ s.filter good, Real.log u.1 * Real.log u.2 := by
    simp [W_shift, sum_filter, s, good, sum_product]
  rw [expr]
  calc
    _ ≤ ∑ _u ∈ s.filter good, 2*(Real.log N)^2 := by
      apply sum_le_sum
      intro u hu
      have hpq := mem_product.mp (mem_filter.mp hu).1
      have hp := mem_filter.mp hpq.1
      have hq := mem_filter.mp hpq.2
      have ppos := hp.2.one_le
      have qpos := hq.2.one_le
      have p_hi := (mem_Icc.mp hp.1).2
      have q_hi := (mem_Ioc.mp hq.1).2
      have npos : 0 < (N:ℝ) := by positivity
      have pn : (u.1:ℝ) ≤ (N:ℝ)^2 := by
        have h := Nat.mul_le_mul_right N hN
        exact_mod_cast (by simpa [sq] using p_hi.trans h : u.1 ≤ N^2)
      have hlp := Real.log_le_log (by positivity : 0 < (u.1:ℝ)) pn
      rw [Real.log_pow] at hlp
      have hlq := Real.log_le_log (by positivity : 0 < (u.2:ℝ)) (show (u.2:ℝ)≤N by exact_mod_cast q_hi)
      have hlN := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))
      have := mul_le_mul hlp hlq (Real.log_nonneg (by exact_mod_cast qpos)) (by positivity)
      norm_num at this
      nlinarith only [this]
    _ = _ := by simp [pairCount, s, good, nsmul_eq_mul]

/-- A finite-set form of Chebyshev's inequality. It bounds the number of
shifts falling below a prescribed level if the major arcs exceed it by δ. -/
theorem exceptional_shifts (N : ℕ) {A : Set Circle₁} (hA : MeasurableSet A)
    {K δ T : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (bound : ∀ x ∉ A, ‖highSum N x‖ ≤ K)
    (s : Finset ℤ) (main : ∀ m ∈ s, T+δ ≤ (MajorArcMainTerm N A (2*m-1)).re) :
    (((s.filter fun m => W_shift N (2*m-1) < T).card : ℝ)*δ^2)
      ≤ K^2*((N:ℝ)*(Real.log N)^2) := by
  let E := s.filter fun m => W_shift N (2*m-1) < T
  let f := Aᶜ.indicator fun x => highSum N x * lowSum N x
  have hf : MemLp f 2 μ := (memLp_cont (continuous_product N)).indicator hA.compl
  have inj : Function.Injective (fun m : ℤ => 2*m-1) := by intro u v he; dsimp at he; omega
  let err := fun m : ℤ => (W_shift N (2*m-1):ℂ) - MajorArcMainTerm N A (2*m-1)
  have err_eq (m : ℤ) : err m = fourierCoeff f (2*m-1) := (minor_coeff N hA _).symm
  have summable : Summable (fun m => ‖err m‖^2) := by
    simp_rw [err_eq]
    exact (parseval hf).summable.comp_injective inj
  have point (m : ℤ) (hm : m ∈ E) : δ ≤ ‖err m‖ := by
    have ⟨hs, hw⟩ := mem_filter.mp hm
    have elo := main m hs
    have re : (err m).re = W_shift N (2*m-1) - (MajorArcMainTerm N A (2*m-1)).re := by
      simp only [err,Complex.sub_re,Complex.ofReal_re]
    have hneg := (neg_le_abs (err m).re).trans (Complex.abs_re_le_norm _)
    linarith only [hneg, re, elo, hw]
  calc
    _ = ∑ _m ∈ E, δ^2 := by simp [E,nsmul_eq_mul]
    _ ≤ ∑ m ∈ E, ‖err m‖^2 := sum_le_sum fun m hm => pow_le_pow_left₀ hδ.le (point m hm) 2
    _ ≤ ∑' m, ‖err m‖^2 := summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ ≤ _ := odd_shift_variance_le N hA hK bound

end
end Erdos287PrimeTheory.ShiftedPairVariance
