import ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds
import Mathlib

namespace Erdos287.Scheme12Calibration
open Filter Finset Chen.LinearSieve
noncomputable section

def cutoff (D : ℝ) : ℕ := ⌊D ^ ((3 : ℝ)⁻¹)⌋₊

theorem cutoff_bounds {D : ℝ} (hD : 1 < D) :
    Real.log D / 3 ≤ Real.log ((cutoff D : ℝ) + 1) ∧
    Real.log ((cutoff D : ℝ) + 1) ≤ Real.log D / 3 + Real.log 2 := by
  have pos : 0 < D := by linarith
  have hr := Real.one_le_rpow hD.le (by norm_num : (0:ℝ) ≤ 3⁻¹)
  have he : Real.log (D ^ ((3 : ℝ)⁻¹)) = Real.log D / 3 := by
    rw [Real.log_rpow pos]; ring
  rw [← he]
  constructor
  · exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  · rw [← Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    unfold cutoff
    linarith [Nat.floor_le (by positivity : 0 ≤ D ^ ((3:ℝ)⁻¹))]

theorem averaged_calibration {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ {ι : Type} (S : Finset ι) (U : ι → Finset ℕ) (w Z : ι → ℝ),
      (∀ x ∈ S, 0 ≤ w x) → (∀ x ∈ S, ∀ p ∈ U x, p.Prime ∧ 2 < p) →
      ∑ x ∈ S, w x * Z x ^ 2 * rosserEval (U x) primeDensity (cutoff D + 1) true D ≤
      (2 * Real.exp Real.eulerMascheroniConstant / 3 + ε) *
        ∑ x ∈ S, w x * Z x ^ 2 * sieveProduct (U x) primeDensity (cutoff D + 1) := by
  let C := 2 * Real.exp Real.eulerMascheroniConstant
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_rosser_upper_polynomial_calibrated 2 3 (ε/2)
    (by norm_num) (by norm_num) le_rfl (by positivity), eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (6 * Real.log 2)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C * Real.log 2 / (ε/2)))]
    with D hall hD hlog hbig
  intro ι S U w Z hw hP
  have hd := Real.log_pos hD
  obtain ⟨h1,h2⟩ := cutoff_bounds hD
  have hz : 2 ≤ cutoff D := by
    by_contra! hn
    have h3 : (cutoff D : ℝ) + 1 ≤ 2 := by exact_mod_cast (show cutoff D + 1 ≤ 2 by omega)
    linarith [Real.log_le_log (by positivity : (0:ℝ) < cutoff D + 1) h3, Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hpos : 0 < Real.log ((cutoff D : ℝ) + 1) := by linarith
  have hlo : 2 ≤ sieveParameter D ((cutoff D : ℝ) + 1) := (le_div_iff₀ hpos).mpr (by linarith)
  have hhi : sieveParameter D ((cutoff D : ℝ) + 1) ≤ 3 := (div_le_iff₀ hpos).mpr (by linarith)
  have bound : C / sieveParameter D ((cutoff D : ℝ) + 1) + ε/2 ≤ C/3 + ε := by
    rw [sieveParameter, div_div_eq_mul_div]
    apply (le_sub_iff_add_le).mp
    apply (div_le_iff₀ hd).mpr
    linarith [mul_le_mul_of_nonneg_left h2 hc.le, (div_le_iff₀ (half_pos he)).mp hbig]
  rw [Finset.mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hp : ∀ p ∈ U x, p.Prime := fun p h => (hP x hx p h).1
  have ho : ∀ p ∈ U x, 2 < p := fun p h => (hP x hx p h).2
  have hv := sieveProduct_nonneg (U x) primeDensity (cutoff D + 1)
    fun p h => (primeDensity_bounds (hp p h) (ho p h)).2.le
  have ub := (hall _ hz hlo hhi _ hp ho).trans (mul_le_mul_of_nonneg_left bound hv)
  refine (mul_le_mul_of_nonneg_left ub (mul_nonneg (hw x hx) (sq_nonneg _))).trans_eq ?_
  unfold C
  ring

end
end Erdos287.Scheme12Calibration
