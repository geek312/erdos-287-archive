import Erdos287.Scheme19CartesianMonotone
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

open Scheme17Fixed Scheme18Assembly Scheme16Dispersion
open Scheme13RootSum Scheme13System Scheme13VectorWeight Scheme13GroupLabels Scheme13Decompose
open Scheme13ContractedBridge Scheme13FactorApplication Scheme13EndpointAssumption Scheme14 Scheme15Rough
attribute [local instance] Scheme18Witness.Separated.inst

/-- The remaining local question, before any summation over boxes or Fourier frequencies. -/
def CartesianEstimateAt (K : ℕ) (β α t : ℝ) : Prop :=
  ∀ (k : ℕ), K = k+2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    ∀ᶠ j : ℕ in atTop, ∀ a : ℕ, ∃ (d : ℕ) (δ : ℝ), 0<δ ∧ δ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1≤Q → (Q:ℝ) ≤ level α X →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ),
      GoodRoots B none (some none) P X α V g →
      (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) →
      ∃ _h : NeZero (B none * P), ∃ q ξ : ℝ, Domain β α t q ξ ∧
        ∀ b ∈ strictInteriorBoxes X j, ∀ c, splitLevel β α t ξ X j b c →
        ∀ x y, ModeSupported (level (β-c) X) x → ModeSupported (level c X) y →
          IntegralEstimate (Coefficients β α t X) (B none * P) β α t δ a d X
            (mode B P X V g α t j b ⌊level β X⌋₊ x y)

theorem mode_contradiction {X a : ℕ} {z v : ℝ}
    (xp : 0 < X) (hl : 4^8*16+4 ≤ log X) (bad : 1 < |z| * log X^a/X)
    (sm : |v| ≤ (4^8*16:ℝ)*|z| / log X)
    (bd : |z-v| ≤ 3*(X/log X^(a+1))) : False := by
  have lp : 0 < log X := by linarith
  have b := (lt_div_iff₀ (Nat.cast_pos.mpr xp : (0:ℝ) < X)).mp bad
  rw [one_mul] at b
  have big : 0 < |z| := pos_of_mul_pos_left ((Nat.cast_pos.mpr xp).trans b) (by positivity)
  have small := (le_div_iff₀ lp).mp sm
  have g := mul_le_mul_of_nonneg_right (show |z| ≤ |z-v|+|v| from
    by simpa using abs_add_le (z-v) v) lp.le
  have u : |z-v| * log X ≤ 3*(X/log X^a) := by
    apply (mul_le_mul_of_nonneg_right bd lp.le).trans
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  have j := (div_lt_iff₀ (by positivity : 0 < log X ^ a)).mpr b
  linarith only [small,g,u,j,mul_le_mul_of_nonneg_left hl big.le,big]

theorem witness_of_cartesian {K : ℕ} {β α t : ℝ} (p : Strip β α t)
    (localBound : CartesianEstimateAt K β α t) : WitnessEstimateAt K β α t := by
  intro k hk B P sys fixed mx a
  filter_upwards [localBound k hk B P sys fixed mx, centered_reduction sys fixed mx p (a+1),
    pre_poisson_pruning sys fixed mx (a+1) β α t] with j lb c e
  obtain ⟨d,δ,dp,du,est⟩ := lb (a+(boxPower j+2))
  refine ⟨8*(boxPower j+2)+d,δ,dp,du,?_⟩
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [est,c,e,eventually_gt_atTop 0,l.eventually_ge_atTop (4^8*16+4)] with X b cc ee xp hp
  change 4^8*16+4 ≤ log X at hp
  have hl : 1 ≤ log X := by linarith
  intro Q ql qu V g f good dy main
  obtain ⟨nz,q,ξ,dom,r⟩ := b Q ql qu V g good dy
  refine ⟨nz,q,ξ,dom,?_⟩
  intro c D split
  have eq : (trimmed B P X V g β f α t j:ℂ) =
          ((∑ b ∈ boxes X j, ∑ l, ∑ h,
            ∑ z ∈ occurrences B P X ⌊level β X⌋₊ V α t j b, summand X (D b) g l h z) -
            mainTerm B P X V g β f α t) := by
    rw [trimmed_boxes,Complex.ofReal_sub,Complex.ofReal_sum]
    congr 1
    apply sum_congr rfl
    intro b _
    rw [←expansion_occurrences,←(D b).exact, show Ioc 0 ⌊level β X⌋₊ = Icc 1 ⌊level β X⌋₊ by ext;simp;omega]
  rw [←eq]
  by_contra no
  have bad := lt_of_not_ge (mt (empty_extraction p hl) no)
  have hy := mode_averaging (B:=B) (P:=P) (V:=V) (g:=g) (f:=f) (j:=j)
    p xp hl (fun b hb => ⟨c b,⟨D b⟩,r b hb _ (split b (mem_filter.mp hb).1)⟩) no
  rw [Complex.norm_real,Real.norm_eq_abs] at bad hy
  apply mode_contradiction xp hp bad hy
  have u := abs_le.mp (cc V g f good main)
  have v := abs_le.mp (ee V g f good main)
  unfold trimmed
  exact abs_le.mpr (by constructor <;> linarith)

theorem packing_of_cartesian (li : FixedLichtman) (rv : RoughShortTwistVariance)
    (w : CartesianEstimateAt (11*2^100388495) (b11+reserve) (2*δ11+reserve) reserve)
    (v : CartesianEstimateAt (26*2^1783596) (b26+reserve) (2*δ26+reserve) reserve) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M) :=
  packing_of_witness li rv (witness_of_cartesian exact11.domain w)
    (witness_of_cartesian exact26.domain v)

end
end Erdos287.Scheme19Rect
