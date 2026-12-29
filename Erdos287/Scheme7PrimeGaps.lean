import Erdos287.Scheme2ParityLock

/-!
# A quantitative gap premise and a uniform integer mesh

The assertion about primes beyond the explicit starting point is a
hypothesis. The estimates below use no zero-free region as an axiom.
-/

namespace Erdos287.Scheme7
open Scheme2

/-- An explicit prime-gap input, with natural logarithms and constant one. -/
def RHPrimeGapBound : Prop :=
  ∀ x : ℝ, 10^190 ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x < p ∧
    (p : ℝ) ≤ x + Real.sqrt x * Real.log x

/-- The mesh also accommodates a block of length M/(4L) below M/2. -/
noncomputable def rhMesh (M : ℕ) : ℕ :=
  ⌊(7/20 : ℝ) * Real.sqrt M / Real.log M⌋₊

private theorem log_ten_bound : Real.log 10 < 7/3 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 10^3)
    (by norm_num : (10 : ℝ)^3 < 2^10)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem log_bound {x : ℝ} (hx : 2 * 10^200 < x) :
    10^97 * Real.log x ≤ 34/100 * Real.sqrt x := by
  have xp : 0 < x := by linarith
  have root : 14*10^99 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) xp.le).mpr
    linarith
  have upper := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt x / 10^100 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt xp.le,
    Real.log_pow] at upper
  norm_num at upper
  linarith only [upper, root, log_ten_bound]

/-- Explicit bounds for the mesh and the real quantity from which it is rounded. -/
theorem rhMesh_bounds {M : ℕ} (hM : 2*10^200 < M) :
    10^97 < rhMesh M ∧ 4 * rhMesh M ≤ M ∧
      (rhMesh M : ℝ) * Real.log M ≤ (7/20 : ℝ) * Real.sqrt M := by
  have huge : 2 * 10^200 < (M : ℝ) := by exact_mod_cast hM
  have mp : 0 < (M : ℝ) := by linarith
  have big : 1 ≤ Real.log M := by
    apply (Real.le_log_iff_exp_le mp).mpr
    linarith [Real.exp_one_lt_d9]
  have pos : 0 < Real.log M := by linarith
  have mul : (rhMesh M : ℝ) * Real.log M ≤ 7/20 * Real.sqrt M :=
    (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have nonneg : 0 ≤ (rhMesh M : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, mul⟩
  · change 10^97 + 1 ≤ rhMesh M
    unfold rhMesh
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    apply (le_div_iff₀ pos).mpr
    linarith only [log_bound huge, pos]
  · have low : 2 ≤ Real.sqrt M := (Real.le_sqrt (by norm_num) mp.le).mpr (by linarith)
    have mid : 2 * Real.sqrt M ≤ (M : ℝ) := by
      simpa only [Real.mul_self_sqrt mp.le] using
        mul_le_mul_of_nonneg_right low (Real.sqrt_nonneg (M : ℝ))
    have : 4 * (rhMesh M : ℝ) ≤ (M : ℝ) := by
      linarith only [mul, mid, low, mul_le_mul_of_nonneg_left big nonneg]
    exact_mod_cast this

/-- A uniform short-interval prime at every integral starting point down to
the integer quotient M/5. -/
theorem uniformShortIntervalPrimes_of_RH {M : ℕ} (hM : 2*10^200 < M)
    (hgap : RHPrimeGapBound) : UniformShortIntervalPrimes M (rhMesh M) := by
  obtain ⟨large, _, mul⟩ := rhMesh_bounds hM
  refine ⟨by omega, ?_⟩
  intro x lo hi
  have huge : (10 : ℝ)^190 ≤ x := by
    exact_mod_cast (show 10^190 ≤ x by omega)
  obtain ⟨p,prime,xp,upper⟩ := hgap x huge
  have lt : x < p := by exact_mod_cast xp
  refine ⟨p, prime, lt, ?_⟩
  have xpos : 0 < (x : ℝ) := by linarith
  have ratio : (M : ℝ) ≤ 6 * x := by
    exact_mod_cast (show M ≤ 6*x by omega)
  have bd : (7/20 : ℝ) * Real.sqrt M ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) xpos.le).mpr
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    linarith
  have lg := Real.log_le_log xpos (show (x : ℝ) ≤ M by exact_mod_cast hi)
  have a : (rhMesh M : ℝ) * Real.log x ≤ Real.sqrt x :=
    (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg _)).trans (mul.trans bd)
  have realGap : (rhMesh M : ℝ) * (↑p - ↑x) ≤ x := by
    calc
      _ ≤ (rhMesh M : ℝ) * (Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith only [upper]) (Nat.cast_nonneg _)
      _ = (rhMesh M : ℝ) * Real.log x * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt xpos.le
  have gap : rhMesh M * (p - x) ≤ x := by
    exact_mod_cast (show (rhMesh M : ℝ) * ↑(p - x) ≤ x by
      rwa [Nat.cast_sub lt.le])
  omega

end Erdos287.Scheme7
