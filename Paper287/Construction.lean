import Paper287.BinaryChoice
import Paper287.StripSupply
import Paper287.EvenReserve
import Paper287.SmoothSparse
import Paper287.Incidence

/-! Conditional counting theorems at the exact parameters of the paper.
All remaining supply conditions are finite and independent of any
target reciprocal sum, tilt, or count of solutions. -/

namespace Paper287.Construction

open scoped Classical
open Finset Filter Topology Real Paper287.Manuscript Paper287.Rounded

/-- Three estimates for the sites in the manuscript, before any choices of subsets. -/
structure Estimates (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) : Prop where
  retained : Layers.mass (allSmooth (lower ρ M) M (paperY M)) ≤ 2*Layers.mass (smooth ρ C M V)
  counts : Incidence.Counts (lower ρ M) M (paperY M) (smooth ρ C M V) (Radius.floorValue ρ)
  odd : StripSupply.OddPools M (paperX M) (paperY M) (Schedule.paperZ M) (strip ρ C M V)

structure Inputs (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) : Prop extends Estimates ρ C M V where
  even : EvenReserve.Valid (lower ρ M) M (paperY M) V

variable {ρ C : ℝ}

theorem smooth_mass_zero (hρ : 1 < ρ) (C : ℝ) (V : ℕ → Finset ℕ) :
    Tendsto (fun M => (Layers.mass (smooth ρ C M (V M)) : ℝ)) atTop (𝓝 0) :=
  SmoothSparse.shrink hρ _ (Eventually.of_forall fun _ => smooth_inside _ _ _ _)
    (Eventually.of_forall fun _ _ hn => smooth_grid hn) PrimeBand.diverges

theorem window {M : ℕ} {V : Finset ℕ} (lo : exp 1 < ρ) (a : Inputs ρ C M V) :
    0 ≤ width ρ M ∧ 40 * width ρ M ≤ (Layers.mass (smooth ρ C M V) : ℝ) := by
  have hr := lt_trans (exp_pos 1) lo
  have hl := (Real.lt_log_iff_exp_lt hr).mpr lo
  have hp : 0 < 100 * log ρ := by linarith
  have hs : 0 ≤ Layers.mass (allSmooth (lower ρ M) M (paperY M)) :=
    sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ (Layers.mass (smooth ρ C M V) : ℝ) := by
    exact_mod_cast (show 0 ≤ Layers.mass (smooth ρ C M V) from sum_nonneg fun _ _ => by positivity)
  have ha : (Layers.mass (allSmooth (lower ρ M) M (paperY M)) : ℝ) ≤
      2 * Layers.mass (smooth ρ C M V) := by exact_mod_cast a.retained
  unfold width
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith

/-- Theorem 1.3 (counting part), including eventual existence, and
Theorem 1.2. The assumptions are on eligible sites before any clearing. -/
theorem weighted_and_unweighted (lo : exp 1 < ρ) (hi : ρ < exp 2) (hC : 0 < C)
    (V : ℕ → Finset ℕ) (h : ∀ᶠ M in atTop, Inputs ρ C M (V M)) :
    Counting.Conclusion ρ (fun M => omitted ρ C M (V M)) := by
  let R := fun M => smooth ρ C M (V M)
  let H := fun M => Layers.mass (R M)
  have hρ : 1 < ρ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans lo
  have hR : ∀ᶠ M in atTop, R M ⊆ Ioc (lower ρ M) M :=
    Eventually.of_forall fun _ => smooth_inside _ _ _ _
  have hy : ∀ᶠ M : ℕ in atTop, 3 ≤ paperY M :=
    (PrimeBand.grows.eventually (eventually_ge_atTop 3)).mono fun M he =>
      Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ PrimeBand.cut M by simpa using he)
  have shrink := smooth_mass_zero hρ C V
  have wide := Incidence.wide R hy hR (h.mono fun _ a => a.counts)
  have pos : ∀ᶠ M in atTop, 0 ≤ H M :=
    Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity
  have cheap := EvenReserve.cheap hρ V H (h.mono fun _ a => a.even) pos wide
  obtain ⟨hk,radii⟩ := Radius.at_floor hρ R hR wide
  apply Counting.rates lo hi _ (fun M => strip ρ C M (V M) ∪ V M) R
    (omitted_sparse ρ hC V) shrink wide
  filter_upwards [h,hy,cheap,radii,BulkBounds.cutoffs,eventually_gt_atTop 0,
    BulkBounds.grid_width H shrink wide pos] with M a hy3 ev rad bounds hm hH
  have hy2 : 2 ≤ paperY M := by omega
  obtain ⟨_,hx,hysq,_⟩ := bounds
  obtain ⟨good,hu,hd⟩ := geometry ρ C M (V M) a.even.sites
  obtain ⟨hw,hw'⟩ := window lo a
  refine ⟨good,hu,hd,?_,fun _ hn => smooth_grid hn,
    StripSupply.cost hm hw hH.2.1 hw' ev,
    StripSupply.supply hy2 hysq a.odd a.even.binary,?_⟩
  · intro n hn
    rcases mem_union.mp hn with hj|hv
    · exact (mem_filter.mp hj).2.2.2.1
    · exact EvenReserve.exact_sites a.even hy2 hx hysq _ hv
  · obtain ⟨r,hk',hr,hl,hq,hr',hc,ht⟩ := rad
    exact MajorArc.minorMajor (smooth_inside ρ C M (V M)) (fun _ hn => smooth_grid hn)
      ⟨_,r,hk,hk',hr,hl,hq,hr',hc,Incidence.high a.counts,ht⟩

/-- The unweighted statement is independent of which valid reserves are
chosen at successive sizes. Only pointwise existence of input data is needed. -/
theorem unweighted_rate (lo : exp 1 < ρ) (hi : ρ < exp 2) (hC : 0 < C)
    (h : ∀ᶠ M in atTop, ∃ V, Inputs ρ C M V) :
    ∃ b : ℝ, -deriv (Thermodynamic.limit ρ⁻¹) b = log ρ - 1 ∧ 0 < Transfer.entropy ρ b ∧
      (∀ᶠ M in atTop, (unweighted (lower ρ M) M (paperX M) (paperY M)).Nonempty) ∧
      Tendsto (fun M => log (unweighted (lower ρ M) M (paperX M)
        (paperY M)).card / M) atTop (𝓝 (Transfer.entropy ρ b)) := by
  classical
  let V := fun M => if t : ∃ U, Inputs ρ C M U then Classical.choose t else ∅
  have good : ∀ᶠ M in atTop, Inputs ρ C M (V M) := by
    filter_upwards [h] with M hm
    simpa only [V,dif_pos hm] using Classical.choose_spec hm
  obtain ⟨b,he,hp,exists_w,_,rate⟩ := weighted_and_unweighted lo hi hC V good
  refine ⟨b,he,hp,?_,rate⟩
  filter_upwards [exists_w] with M a
  exact a.1.mono a.2

/-- Uniformity is required only over eligible middle-half choices. -/
def Uniform (ρ C : ℝ) : Prop :=
  ∀ᶠ M in atTop, ∀ V, EvenReserve.Valid (lower ρ M) M (paperY M) V →
    BinaryChoice.Middle (lower ρ M) M V → Estimates ρ C M V

/-- The existence of the even reserve is a conclusion. -/
theorem available (lo : exp 1 < ρ) (h : Uniform ρ C) :
    ∀ᶠ M in atTop, ∃ V, Inputs ρ C M V ∧ BinaryChoice.Middle (lower ρ M) M V := by
  filter_upwards [BinaryChoice.eventual lo,h] with M existsV est
  obtain ⟨V,hv,hm⟩ := existsV
  exact ⟨V,⟨est V hv hm,hv⟩,hm⟩

/-- Weighted existence and both rates for a family of middle-half reserves
constructed from the arithmetic estimates. -/
theorem both_rates (lo : exp 1 < ρ) (hi : ρ < exp 2) (hC : 0 < C) (h : Uniform ρ C) :
    ∃ V : ℕ → Finset ℕ,
      (∀ᶠ M in atTop, EvenReserve.Valid (lower ρ M) M (paperY M) (V M) ∧
        BinaryChoice.Middle (lower ρ M) M (V M)) ∧
      Counting.Conclusion ρ (fun M => omitted ρ C M (V M)) := by
  let P := fun M V => Inputs ρ C M V ∧ BinaryChoice.Middle (lower ρ M) M V
  let V := fun M => if t : ∃ U, P M U then Classical.choose t else ∅
  have a : ∀ᶠ M in atTop, P M (V M) := by
    filter_upwards [available lo h] with M hm
    change ∃ U, P M U at hm
    simpa only [V,dif_pos hm] using Classical.choose_spec hm
  exact ⟨V,a.mono fun _ hv => ⟨hv.1.even,hv.2⟩,
    weighted_and_unweighted lo hi hC V (a.mono fun _ hv => hv.1)⟩

/-- Theorem 1.2 conditional on the three explicitly listed estimates. -/
theorem theorem_1_2 (lo : exp 1 < ρ) (hi : ρ < exp 2) (hC : 0 < C) (h : Uniform ρ C) :
    ∃ b : ℝ, -deriv (Thermodynamic.limit ρ⁻¹) b = log ρ - 1 ∧ 0 < Transfer.entropy ρ b ∧
      (∀ᶠ M in atTop, (unweighted (lower ρ M) M (paperX M) (paperY M)).Nonempty) ∧
      Tendsto (fun M => log (unweighted (lower ρ M) M (paperX M)
        (paperY M)).card / M) atTop (𝓝 (Transfer.entropy ρ b)) := by
  apply unweighted_rate lo hi hC
  filter_upwards [available lo h] with M a
  obtain ⟨V,hv,_⟩ := a
  exact ⟨V,hv⟩

end Paper287.Construction
