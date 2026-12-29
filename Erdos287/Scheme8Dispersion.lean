import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponent tests for the eleven-group signed dispersion estimate

The Type I spectral term uses the averaged interval column and the
Kim--Sarnak exponent 7/32. The two affine branches of its maximum are
tested separately. The Type II calculation includes the floor branch
and the estimates needed to discard the arithmetic errors.
These are inequalities of real exponents. Analytic estimates producing
the listed exponents are separate inputs to the paper argument.
-/

namespace Erdos287.Scheme8.Dispersion

noncomputable def level : ℝ := 5455 / 10000
noncomputable def aux : ℝ := 3 / 1000000
noncomputable def gap : ℝ := 1 / 20000
noncomputable def σ (ξ : ℝ) : ℝ := 286 / 1000 + 9 / 25 * (ξ - 1 / 2 + gap)

theorem level_slack :
    (6 : ℝ)/11 < 54549/100000 ∧ 54549/100000 < level ∧
    2/1000000 < aux ∧ aux < gap/2 := by
  norm_num [level, aux, gap]

theorem sigma_bounds {ξ : ℝ} (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level) :
    1/4 < σ ξ ∧ σ ξ < 1/3 ∧ 2*(1-3*σ ξ) ≤ 29/100 ∧
      92/1000 < 1-3*σ ξ ∧ σ ξ < 43/125 := by
  unfold σ level gap at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The Type I spectral input concerns only the range m ≤ θ + ξ.
The power losses in the three fourth-power estimates can include
a fixed loss of 10^(-10) as well as a sufficiently small epsilon. -/
theorem typeI {θ ξ ρ s m : ℝ}
    (q : 0 ≤ θ) (Q : θ ≤ aux) (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level)
    (a : ξ - (σ ξ - gap) ≤ ρ) (b : ρ ≤ level - (σ ξ - gap))
    (rs : s = ξ - ρ) (long : σ ξ ≤ m) (cut : m ≤ θ + ξ) :
    1/5 < ρ ∧ 1/5 < s ∧
    θ + s - m ≤ -47/1000000 ∧
    3*θ + s - m ≤ -41/1000000 ∧
    (ρ + θ + ξ - m) - (θ + 2*ρ) ≤ -1/20000 ∧
    (2*ρ + s + m - 1) - (θ + 2*ρ) ≤ -19019/125000 ∧
    -(θ + 2*ρ) ≤ -107/250 ∧ θ/2 - s ≤ -480797/2000000 ∧
    8*θ + 4*ρ + s - 1 - m ≤ -461/62500 ∧
    8*θ + 4*ρ + s - 1 - m + (7/32)*(2*ξ - 2*θ - 4*ρ) ≤ -24337/16000000 ∧
    8*θ + 2*ρ + s - 3*m ≤ -24619/250000 := by
  unfold σ aux level gap at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Both branches of the Poisson cutoff h are covered. The estimates
include QS/V, QRS/M, QS²/M, (QRS)²/(x M) and the short factor length. -/
theorem typeII {θ ξ ρ s ν k h : ℝ}
    (_q : 0 ≤ θ) (Q : θ ≤ aux) (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level)
    (v : 1 - 3 * σ ξ ≤ ν) (V : ν ≤ 29/100)
    (a : ξ - (ν - gap) ≤ ρ) (b : ρ ≤ level - (ν - gap))
    (rs : s = ξ - ρ) (t : k = ν - s)
    (cut : h ≤ max 0 (θ + 2*ρ + s - 1 + ν)) :
    1/5 < ρ ∧ 9/100 < s ∧
    θ + s - ν ≤ -47/1000000 ∧
    θ + ξ + ν - 1 ≤ -164497/1000000 ∧
    θ + 2*s + ν - 1 ≤ -130097/1000000 ∧
    2*(θ + ξ) + ν - 2 ≤ -309497/500000 ∧
    1/128 - ν/8 ≤ -15153/4000000 ∧
    h - s ≤ -1703/1000000 ∧
    4*θ + 2*k + h - ν ≤ -1641/1000000 ∧
    5*θ + k + ν/2 + h - ρ ≤ -2429/125000 ∧
    9*θ/2 + k + h - ρ/2 ≤ -73317/2000000 := by
  unfold σ aux level gap at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try linarith
  rcases le_max_iff.mp cut with cut | cut <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Erdos287.Scheme8.Dispersion
