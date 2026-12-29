import Paper287.BulkBounds
import Paper287.PrimeSupply
import Paper287.SmoothHit

/-! Connecting the four stages to both counts. In particular, no
existence or asymptotic count of weighted solutions is assumed. -/

namespace Paper287.Counting

open Finset Filter Topology Real Paper287.Chains Paper287.Transfer Paper287.Rounded
open Paper287.Isolation Paper287.Schedule

/-- U is the union of candidate clearing sites, R the smooth reservoir.
B consists of the mandatory omissions. The deletions condition concerns
their positions alone. -/
structure Stock (L M X Y : ℕ) (B U R : Finset ℕ) : Prop where
  positions : B ∪ U ∪ R ∈ deletions (Ioo (L+1) M)
  mandatory : Disjoint U B
  smooth : Disjoint (B ∪ U) R
  exactU : ∀ n ∈ U, ExactSite M X n
  gridR : ∀ n ∈ R, n ∣ oddLcm Y
  cost : Layers.mass U ≤ 3 * Layers.mass R / 40
  pools : PrimeSupply.Supply M X Y (paperZ M) U
  arcs : SmoothHit.MinorMajor L M Y R

variable {L M X Y : ℕ} {B U R D : Finset ℕ}

theorem inside (a : Stock L M X Y B U R) : B ∪ U ∪ R ⊆ Ioc L M := by
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Ioo.mp ((mem_deletions.mp a.positions).1 hn)
  exact mem_Ioc.mpr (by omega)

/-- All residuals on the free interval are cleared by the same schedule.
Only the chosen subsets, and not the available sites, depend on D. -/
theorem four_stage (a : Stock L M X Y B U R) (hD : D ⊆ Ioc L M) :
    Cleared M X Y B (B ∪ U ∪ R) R (Layers.mass R) (residual L M X Y B D) := by
  exact Descent.clear (PrimeSupply.plan a.pools) (initial hD) a.exactU a.cost a.mandatory
    a.smooth (mem_deletions.mpr ⟨Subset.refl _,(mem_deletions.mp a.positions).2⟩)

/-- The precise finite statement needed for the lower entropy bound. -/
theorem finite_bulk (a : Stock L M X Y B U R)
    (hX : Y ≤ X) (hY : Y^2 ≤ M) (hp : 0 < Layers.mass R) (hs : Layers.mass R < 1)
    (grid : (M : ℚ) / oddLcm Y ≤ Layers.mass R / 80) (t : ℝ)
    (tilt : Pressure.mean (Ioc L M \ freeze L M (B ∪ U ∪ R)) M t =
      (W M X Y (Ioc L M \ B) : ℝ) - 1 - Layers.mass R/2)
    (hv : ∀ S : Finset ℕ, S ⊆ Ioc L M → ∀ b : ℝ,
      2 * Pressure.variance S M b ≤ ((Layers.mass R : ℝ)/80)^2) :
    Bulk L M X Y (Ioc L M \ freeze L M (B ∪ U ∪ R)) (B ∪ U ∪ R) B t
      ((Layers.mass R : ℝ)/80) := by
  have hR : R ⊆ Ioc L M := fun _ hn => inside a (mem_union_right _ hn)
  have ne : R.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h, Layers.mass] at hp
  obtain ⟨n,hn⟩ := (show R.Nonempty from ne)
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (hR hn)
  have hB : B ⊆ Ioc L M := fun _ h => inside a (mem_union_left _ (mem_union_left _ h))
  have hpos : 0 < Y := lt_of_lt_of_le (by norm_num) a.pools.y
  apply bulk_of_reservoir (lo.trans_le hi) (interior _ _ _) (mem_deletions.mp a.positions).1
    (separated _ _ _) hB hp grid tilt (hv _ sdiff_subset t) (R := R)
  · exact fun _ hd _ => four_stage a ((mem_deletions.mp hd).1.trans sdiff_subset)
  · exact fun _ h => exact_grid hpos hX hY (a.gridR _ h)
  · exact SmoothHit.hits ⟨n,hn⟩ hR a.gridR hs a.arcs

/-- The growth rates and the exact defining saddle equation. -/
def Conclusion (ρ : ℝ) (B : ℕ → Finset ℕ) : Prop :=
  ∃ b : ℝ, -deriv (Thermodynamic.limit ρ⁻¹) b = log ρ - 1 ∧ 0 < entropy ρ b ∧
    (∀ᶠ M in atTop, (weighted (lower ρ M) M (paperX M) (paperY M) (B M)).Nonempty ∧
      weighted (lower ρ M) M (paperX M) (paperY M) (B M) ⊆
      unweighted (lower ρ M) M (paperX M) (paperY M)) ∧
    Tendsto (fun M => log (weighted (lower ρ M) M (paperX M)
      (paperY M) (B M)).card / M) atTop (𝓝 (entropy ρ b)) ∧
    Tendsto (fun M => log (unweighted (lower ρ M) M (paperX M)
      (paperY M)).card / M) atTop (𝓝 (entropy ρ b))

/-- Conditional only on reservoir sizes and the finite supply conditions.
The tilt, the concentration estimate, and both exponential counts are outputs. -/
theorem rates {ρ : ℝ} (lo : exp 1 < ρ) (hi : ρ < exp 2)
    (B U R : ℕ → Finset ℕ)
    (sparse : Tendsto (fun M => ((B M).card : ℝ) / M) atTop (𝓝 0))
    (shrink : Tendsto (fun M => (Layers.mass (R M) : ℝ)) atTop (𝓝 0))
    (wide : Tendsto (fun M : ℕ => (M : ℝ) * (Layers.mass (R M) : ℝ)^2) atTop atTop)
    (supply : ∀ᶠ M in atTop, Stock (lower ρ M) M (paperX M) (paperY M) (B M) (U M) (R M)) :
    Conclusion ρ B := by
  have hρ : 1 < ρ := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) lo
  have hp := zero_lt_one.trans hρ
  have h₁ : 1 < log ρ := (Real.lt_log_iff_exp_lt hp).mpr lo
  have h₂ : log ρ < 2 := (Real.log_lt_iff_lt_exp hp).mpr hi
  let T := fun M => B M ∪ U M ∪ R M
  let F := fun M => freeze (lower ρ M) M (T M)
  let H := fun M => Layers.mass (R M)
  have sf : Tendsto (fun M => ((F M).card : ℝ) / M) atTop (𝓝 0) :=
    sparse_freeze (lower ρ) B U R sparse shrink (supply.mono fun _ a => ⟨inside a,a.cost⟩)
  have sub : ∀ᶠ M in atTop, B M ⊆ F M := Eventually.of_forall fun M _ hn =>
    frozen _ _ _ (mem_union_left _ (mem_union_left _ hn))
  obtain ⟨b,t,eq,pos,conv,means,roots⟩ :=
    TiltLimit.reservoir_solution h₁ h₂ hρ F B H sf sub shrink
  have var := Variance.eventually_H80 (inv_pos.mpr hp) (lower ρ) (lower_ratio hρ) H wide
  have windows := BulkBounds.grid_width H shrink wide
    (Eventually.of_forall fun M => sum_nonneg fun _ _ => by positivity)
  have bulk : ∀ᶠ M in atTop,
      Bulk (lower ρ M) M (paperX M) (paperY M) (Ioc (lower ρ M) M \ F M)
        (T M) (B M) (t M) ((H M : ℝ)/80) := by
    filter_upwards [supply,roots,var,windows,BulkBounds.cutoffs] with M a root hv hh hc
    exact finite_bulk a hc.2.1 hc.2.2.1 hh.1 hh.2.1 hh.2.2 (t M) ((root _).mpr rfl) hv
  refine ⟨b,eq,pos,?_,sparse_rates hρ F T B t (fun M => (H M : ℝ)/80)
    sf bulk conv means (by simpa using shrink.div_const 80)⟩
  filter_upwards [bulk,paper_inclusion] with M a inc
  exact ⟨BulkBounds.nonempty a,inc _ _⟩

end Paper287.Counting
