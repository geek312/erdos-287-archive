import Divisors287.SharpBox
import Divisors287.BoxSum
import Divisors287.Budget
import Erdos287.ClassicalDI.Dispersion.MomentInputs

namespace Erdos287.ClassicalDI.DivisorBounds
open Finset Denominator SieveModel
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] sieveDimension M0 groupCount blockSize

def eta (A : IntegerTemplate sieveDimension) : ℝ :=
  Moments145.smoothI / (2000 * (A.modulus:ℝ) * (modulus A:ℝ))

theorem eta_pos (A : IntegerTemplate sieveDimension) : 0 < eta A := by
  have := Moments145.smoothI_pos
  have := A.modulus_pos
  have := modulus_pos A
  unfold eta
  positivity

theorem norm_bound (k U D : ℕ) {N X : ℝ} (hN : 1 < N) (hX : N ≤ X) :
    ZeroMomentMellin.zeroMomentNormalizationR k U D N ≤
      (preSieveModulus U D:ℝ) * (loss X)^k := by
  let W := preSieveModulus U D
  have hW : (0:ℝ) < W := by exact_mod_cast preSieveModulus_pos U D
  have hr : (W.totient:ℝ) / W ≤ 1 := (div_le_one hW).mpr (by exact_mod_cast Nat.totient_le W)
  have hlog := Real.log_pos hN
  rw [ZeroMomentMellin.zeroMomentNormalizationR_eq_totient]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left hlog.le hr).trans
    ((Real.log_le_log (one_pos.trans hN) hX).trans (le_add_of_nonneg_left one_pos.le))

theorem normalized (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N X x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hX : N ≤ X) (hx : x / A.modulus ≤ N) (h : 1 < N) :
    eta A * x ≤ (∑ r ∈ sieveSet A N, weight A N h r) * loss X^sieveDimension := by
  let Z := Moments145.zeroReference A N
  let W : ℝ := modulus A
  have hz := Moments145.Analytic.actual_zero_bounds A hD hN
  have s : Z ≤ 2 * (∑ r ∈ sieveSet A N, weight A N h r) := by
    have hhalf : (1/2:ℝ) ≤ 1 - momentError := by norm_num [momentError]
    linarith only [(mul_le_mul_of_nonneg_right hhalf hz.1.le).trans hz.2.1]
  have hl := loss_pos (h.le.trans hX)
  let R := ZeroMomentMellin.zeroMomentNormalizationR sieveDimension preCutoff A.modulus N
  have hr : 0 < R := ZeroMomentMellin.zeroMomentNormalizationR_pos _ _ _ h
  have hz' : Z * R =
      ((Template145.sieveWindowUpper N:ℝ) - Template145.sieveWindowLower N) *
        Moments145.smoothI := div_mul_cancel₀ _ hr.ne'
  have hd : (0:ℝ) < A.modulus := by exact_mod_cast A.modulus_pos
  have hw : 0 < W := by unfold W; exact_mod_cast modulus_pos A
  have a : x / A.modulus / 1000 ≤
      (Template145.sieveWindowUpper N:ℝ) - Template145.sieveWindowLower N :=
    (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 1000)).trans
      (Template145.sieveWindow_bounds (Dispersion.thousand_le_of_quarter_le hN)).2.2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*W)
  calc
    _ = x / A.modulus / 1000 * Moments145.smoothI := by
      change Moments145.smoothI / (2000 * (A.modulus:ℝ) * W) * x * (2*W) = _
      field_simp
      ring
    _ ≤ Z * R := hz' ▸ mul_le_mul_of_nonneg_right a Moments145.smoothI_pos.le
    _ ≤ Z * (W * loss X^sieveDimension) :=
      mul_le_mul_of_nonneg_left (norm_bound _ _ _ h hX) hz.1.le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ W * loss X^sieveDimension)
      linarith only [hh]

theorem variance (A : IntegerTemplate sieveDimension) {N X : ℝ}
    (hN : 1 < N) (hX : N ≤ X)
    (ht : ∀ n ∈ sieveSet A N, (n:ℝ) ≤ X) :
    (∑ r ∈ sieveSet A N, weight A N hN r ^ 2) ≤
      2 * X * Denominator.loss X ^ (15*sieveDimension) := by
  have small : (N ^ δ)^4 ≤ X := by
    rw [← Real.rpow_mul_natCast (one_pos.trans hN).le]
    exact (Real.rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [δ] : δ * ((4:ℕ):ℝ) ≤ 1)).trans ((Real.rpow_one _).le.trans hX)
  refine le_trans ?_ (short_weight_sharp A (coefficients N hN) (hN.le.trans hX)
    small (fun _ hd => (coefficients_support hN hd).2) (fun _ hd => coefficients_squarefree hN hd)
    (abs_coefficients_le_one N hN) ht)
  apply sum_le_sum
  intro n _
  unfold weight
  split
  · exact le_rfl
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- Positive useful mass implies nonempty support. -/
theorem present {t : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → Fin 145 → ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (hx : ∀ i ∈ t, ∀ g, 0 ≤ X i g)
    (hp : 0 < groupFirstMoment t w X)
    (h : 145 * (∑ i ∈ t, w i) * groupSecondMoment t w X /
       groupFirstMoment t w X ^ 2 ≤ 37163 / 10000)
    (hz : 0 < ∑ i ∈ t, w i) : (useful t X).Nonempty := by
  by_contra! hg
  have a := many hw hx hp h
  rw [hg, sum_empty, mul_zero] at a
  exact hz.not_ge a

end
end Erdos287.ClassicalDI.DivisorBounds
