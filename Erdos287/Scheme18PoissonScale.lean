import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

/-- The progression is indexed by the integers in the residue class, with no truncation. -/
def progression (Φ : ℝ → ℂ) (M : ℝ) (a : ℤ) (Q : ℕ) : ℂ :=
  ∑' m : {m : ℤ // m ≡ a [ZMOD (Q:ℤ)]}, Φ ((m.val:ℝ)/M)

def phase (x : ℝ) (h : ℤ) : ℂ := fourier h (x : UnitAddCircle)

theorem phase_exp (x : ℝ) (h : ℤ) :
    phase x h = Complex.exp (2 * π * Complex.I * h * x) := by
  rw [phase,fourier_coe_apply]
  simp

theorem phase_norm (x : ℝ) (h : ℤ) : ‖phase x h‖ = 1 :=
  (AddCircle.toCircle (h • (x : UnitAddCircle))).norm_coe

theorem transform_scaled (Φ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (fun x : ℝ => Φ (x/r)) ξ = (r:ℂ) * 𝓕 Φ (r*ξ) := by
  rw [fourier_real_eq_integral_exp_smul,fourier_real_eq_integral_exp_smul]
  let F (v : ℝ) := Complex.exp (↑(-2*π*v*(r*ξ)) * Complex.I) • Φ v
  calc
    _ = ∫ v : ℝ, F (v/r) := by
      congr 1
      ext1 v
      unfold F
      rw [show -2*π*(v/r)*(r*ξ) = -2*π*v*ξ by field_simp]
    _ = _ := by rw [Measure.integral_comp_div,abs_of_pos hr,Complex.real_smul]

theorem poisson_scaled {Φ : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hs : HasCompactSupport Φ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∑' n : ℤ, Φ ((x+n)/r)) =
    (r:ℂ) * ∑' h : ℤ, phase x h * 𝓕 Φ (r*h) := by
  have sd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Φ (x/r)) :=
    hf.comp (contDiff_id.div_const r)
  have sc : HasCompactSupport (fun x : ℝ => Φ (x/r)) := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using hs.comp_smul (inv_ne_zero hr.ne')
  let f := sc.toSchwartzMap sd
  refine (f.tsum_eq_tsum_fourier x).trans ?_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro h
  change 𝓕 (fun y : ℝ => Φ (y/r)) h * phase x h = _
  rw [transform_scaled Φ hr]
  ring

theorem poisson_ap_exact {Φ : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hs : HasCompactSupport Φ) {M : ℝ} (hm : 0 < M) (a : ℤ) {Q : ℕ} (hq : 0 < Q) :
    progression Φ M a Q =
    ((M/(Q:ℝ):ℝ):ℂ) * ∑' h : ℤ, phase ((a:ℝ)/Q) h * 𝓕 Φ ((M/Q)*h) := by
  let f : ℤ → {m : ℤ // m ≡ a [ZMOD (Q:ℤ)]} := fun n =>
    ⟨a+Q*n,Int.modEq_iff_dvd.mpr ⟨-n,by ring⟩⟩
  have b : Function.Bijective f := by
    constructor
    · intro i j h
      have eq := congrArg Subtype.val h
      exact mul_left_cancel₀ (show (Q:ℤ) ≠ 0 by positivity) (add_left_cancel eq)
    · rintro ⟨m,hm⟩
      obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp hm.symm
      exact ⟨n,Subtype.ext (show a+Q*n=m by omega)⟩
  let e := Equiv.ofBijective f b
  unfold progression
  rw [← e.tsum_eq,← poisson_scaled hf hs (by positivity : 0 < M/(Q:ℝ))]
  apply tsum_congr
  intro n
  change Φ (((a+(Q:ℤ)*n:ℤ):ℝ)/M) = _
  congr 1
  push_cast
  field_simp

end
end Erdos287.Scheme18Poisson

