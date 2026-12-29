import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Real exponent inequalities for the signed distribution argument

These are the affine estimates in Section 6 of varying-root-dispersion.tex.
All length variables and σ are exponents to base x.  In Type I the diagonal
controls a squared relative error and the four spectral terms control the
fourth power.  In Type II all three terms control a squared relative error.
The analytic estimates giving these monomials are outside this module.
-/

namespace Erdos287.Scheme6.Dispersion

noncomputable def level : ℝ := 5383 / 10000
noncomputable def aux : ℝ := 3 / 1000000
noncomputable def gap : ℝ := 1 / 20000
noncomputable def σ (ξ : ℝ) : ℝ := 2917 / 10000 + 52 / 125 * (ξ - 1 / 2 + gap)

theorem level_slack :
    (78 : ℝ)/145 < 2029/3770 ∧ 2029/3770 < level ∧ level < 7/13 ∧
    2/1000000 < aux ∧ aux < gap/2 := by
  norm_num [level, aux, gap]

theorem sigma_bounds {ξ : ℝ} (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level) :
    7 / 24 < σ ξ ∧ σ ξ < 4 / 13 ∧ 1 / 13 < 1 - 3 * σ ξ := by
  unfold σ level gap at *
  constructor
  · linarith
  constructor <;> linarith

/-- All endpoints of the Type I table, without an upper bound on m. -/
theorem typeI {θ ξ ρ s m : ℝ}
    (_q : 0 ≤ θ) (Q : θ ≤ aux) (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level)
    (a : ξ - (σ ξ - gap) ≤ ρ) (b : ρ ≤ level - (σ ξ - gap))
    (rs : s = ξ - ρ) (long : σ ξ ≤ m) :
    0 < ρ ∧ 0 < s ∧
    θ + s - m ≤ -47 / 1000000 ∧
    3 * θ + s - m ≤ -41 / 1000000 ∧
    7 * θ + 4 * ρ + 2 * s - 2 ≤ -4619862 / 10000000 ∧
    8 * θ + 4 * ρ + s - 1 - m ≤ -51776 / 1000000 ∧
    7 * θ + 3 * ρ + 2 * s - 1 - m ≤ -3362 / 10000000 ∧
    8 * θ + 2 * ρ + s - 3 * m ≤ -128476 / 1000000 := by
  unfold σ aux level gap at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Natural cutoff H = Q R² S / M. Here k is the exponent of V/S. -/
theorem typeII_natural {θ ξ ρ s ν k h : ℝ}
    (_q : 0 ≤ θ) (Q : θ ≤ aux) (_lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level)
    (v : 1 - 3 * σ ξ ≤ ν) (V : ν ≤ 1 / 4)
    (_a : ξ - (ν - gap) ≤ ρ) (b : ρ ≤ level - (ν - gap))
    (rs : s = ξ - ρ) (t : k = ν - s) (cut : h = θ + 2 * ρ + s - 1 + ν) :
    h - s ≤ -3362 / 10000000 ∧
    4 * θ + 2 * k + h - ν ≤ -2742 / 10000000 ∧
    5 * θ + k + ν / 2 + h - ρ ≤ -86632 / 1000000 ∧
    9 * θ / 2 + k + h - ρ / 2 ≤ -674585 / 10000000 := by
  unfold σ aux level gap at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The unit cutoff H = 1. -/
theorem typeII_floor {θ ξ ρ s ν k : ℝ}
    (_q : 0 ≤ θ) (Q : θ ≤ aux) (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level)
    (v : 1 - 3 * σ ξ ≤ ν) (V : ν ≤ 1 / 4)
    (_a : ξ - (ν - gap) ≤ ρ) (b : ρ ≤ level - (ν - gap))
    (rs : s = ξ - ρ) (t : k = ν - s) :
    -s ≤ -769892 / 10000000 ∧
    4 * θ + 2 * k - ν ≤ -48088 / 1000000 ∧
    5 * θ + k + ν / 2 - ρ ≤ -124935 / 1000000 ∧
    9 * θ / 2 + k - ρ / 2 ≤ -1057615 / 10000000 := by
  unfold σ aux level gap at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The full Type II interval with H = max(1, Q R² S / M). -/
theorem typeII {θ ξ ρ s ν k h : ℝ}
    (q : 0 ≤ θ) (Q : θ ≤ aux) (lo : 1 / 2 - gap ≤ ξ) (hi : ξ ≤ level)
    (v : 1 - 3 * σ ξ ≤ ν) (V : ν ≤ 1 / 4)
    (a : ξ - (ν - gap) ≤ ρ) (b : ρ ≤ level - (ν - gap))
    (rs : s = ξ - ρ) (t : k = ν - s)
    (cut : h = max 0 (θ + 2 * ρ + s - 1 + ν)) :
    0 < ρ ∧ 0 < s ∧ θ + s - ν ≤ -47 / 1000000 ∧
    h - s ≤ -3362 / 10000000 ∧
    4 * θ + 2 * k + h - ν ≤ -2742 / 10000000 ∧
    5 * θ + k + ν / 2 + h - ρ ≤ -86632 / 1000000 ∧
    9 * θ / 2 + k + h - ρ / 2 ≤ -674585 / 10000000 := by
  obtain ⟨hs, d, p, w⟩ := typeII_floor q Q lo hi v V a b rs t
  refine ⟨?_, by linarith only [hs], ?_, ?_⟩
  · unfold gap at lo a
    linarith only [lo, a, V]
  · unfold aux at Q
    unfold gap at a
    linarith only [Q, a, rs]
  rcases max_choice (0 : ℝ) (θ + 2 * ρ + s - 1 + ν) with hz | hn
  · have h0 := cut.trans hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hs, d, p, w, h0]
  · exact typeII_natural q Q lo hi v V a b rs t (cut.trans hn)

end Erdos287.Scheme6.Dispersion
