import Erdos287.Scheme18PoissonAP
import Mathlib.Analysis.MellinInversion

namespace Erdos287.Scheme18Mellin
open Real MeasureTheory Set Filter Scheme18Poisson
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

/-- Compact support bounded away from zero, with a smooth extension by zero. -/
structure Cutoff (Φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Φ
  bounds : ∃ a b : ℝ, 0 < a ∧ tsupport Φ ⊆ Set.Icc a b

def logWeight (Φ : ℝ → ℂ) (σ u : ℝ) := Real.exp (-σ*u) • Φ (Real.exp (-u))
def line (Φ : ℝ → ℂ) (σ t : ℝ) := mellin Φ (σ + 2*π*t*Complex.I)

variable {Φ : ℝ → ℂ}

theorem log_smooth (h : Cutoff Φ) (σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (logWeight Φ σ) := by
  have := h.smooth
  unfold logWeight
  fun_prop

theorem log_compact (h : Cutoff Φ) (σ : ℝ) :
    HasCompactSupport (logWeight Φ σ) := by
  obtain ⟨a,b,ha,s⟩ := h.bounds
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-log b) (b:=-log a))
  intro u hu
  have p : Φ (Real.exp (-u)) ≠ 0 := fun e => hu (by rw [logWeight,e,smul_zero])
  have q := s (subset_closure (show Real.exp (-u) ∈ Function.support Φ from p))
  have lo := log_le_log ha q.1
  have hi := log_le_log (Real.exp_pos _) q.2
  rw [Real.log_exp] at lo hi
  exact ⟨by linarith,by linarith⟩

theorem line_fourier (Φ : ℝ → ℂ) (σ : ℝ) :
    line Φ σ = 𝓕 (logWeight Φ σ) := by
  funext t
  rw [line,mellin_eq_fourier]
  unfold logWeight
  simp [mul_div_cancel_left₀ _ (show 2*π ≠ 0 by positivity)]

theorem line_integrable (h : Cutoff Φ) (σ : ℝ) : Integrable (line Φ σ) := by
  rw [line_fourier]
  exact (𝓕 ((log_compact h σ).toSchwartzMap (log_smooth h σ))).integrable

theorem moment_integrable (h : Cutoff Φ) (σ : ℝ) (k : ℕ) :
    Integrable (fun t => |t|^k * ‖line Φ σ t‖) := by
  rw [line_fourier]
  simp only [←Real.norm_eq_abs]
  exact (𝓕 ((log_compact h σ).toSchwartzMap (log_smooth h σ))).integrable_pow_mul _ _

theorem line_decay (h : Cutoff Φ) (σ t : ℝ) (k : ℕ) :
    |t|^k * ‖line Φ σ t‖ ≤ decayCost (logWeight Φ σ) k := by
  rw [line_fourier]
  exact fourier_decay (log_smooth h σ) (log_compact h σ) _ _

theorem log_inversion (h : Cutoff Φ) (σ u : ℝ) :
    𝓕⁻ (line Φ σ) u = logWeight Φ σ u := by
  have i := line_integrable h σ
  rw [line_fourier] at i ⊢
  have c := (log_smooth h σ).continuous
  exact (c.integrable_of_hasCompactSupport (log_compact h σ)).fourierInv_fourier_eq i c.continuousAt

theorem smooth_mellin_inversion (h : Cutoff Φ) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin Φ) x = Φ x := by
  rw [mellinInv_eq_fourierInv _ _ hx]
  change (x:ℂ)^(-(σ:ℂ)) • 𝓕⁻ (line Φ σ) (-log x) = _
  rw [log_inversion h,logWeight,neg_neg,neg_mul_neg,Real.exp_log hx]
  norm_cast
  rw [mul_comm σ, ← rpow_def_of_pos hx, ← Complex.ofReal_cpow hx.le]
  norm_cast
  rw [smul_smul,←Real.rpow_add hx,neg_add_cancel,Real.rpow_zero,one_smul]

end
end Erdos287.Scheme18Mellin

