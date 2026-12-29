import Erdos287.Scheme17Separation
import Erdos287.Scheme18WitnessFinal
import verification.Scheme16Integral

namespace Erdos287.Scheme18Assembly
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme13RootReindex Scheme13LabelResidue Scheme13RootSum Scheme13System
open Scheme13Mertens Scheme13VectorWeight Scheme13GroupLabels Scheme13Decompose
open Scheme13ContractedBridge Scheme13FactorApplication Scheme13EndpointAssumption
open Scheme12AuxModel (Sites)
open Scheme14 Scheme15Rough Scheme11Grouped

open Scheme16Dispersion Scheme17Prune

open MeasureTheory Scheme17Fixed Scheme18Witness Scheme16Div
open scoped Classical
attribute [local instance] Scheme18Witness.Separated.inst

theorem fixed_family_of_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {model : Model} {X : ℕ} {t : ℝ}
    (P : Ω → Packet) (pref mass : Ω → ℝ)
    (ok : ∀ x, 0 ≤ pref x ∧ Sized (P x) ∧ scale (P x) ≤ (X:ℝ)^100 ∧
      model (bare (P x)) (pref x) (mass x))
    (mn : ∀ x, 0 ≤ mass x) (mi : Integrable mass μ)
    (fi : Integrable (fun x => pref x * ‖form (P x)‖^2) μ)
    (budget : (∫ x, mass x ∂μ) ≤ (X:ℝ)^(t/4)) :
    FixedFamily model X t (∫ x, pref x * ‖form (P x)‖^2 ∂μ) := by
  let f := fun x => pref x * ‖form (P x)‖^2
  have fn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (ok x).1 (sq_nonneg _)
  let S := ∫ x, f x ∂μ
  have sn : 0 ≤ S := integral_nonneg fn
  rcases eq_or_lt_of_le sn with h | h
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x => x.elim0, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h.symm
  obtain ⟨x,hx,avg⟩ := select_integral_ratio fi mi fn mn h
  refine ⟨1, fun _ => P x, fun _ => S / f x, fun _ => pref x, fun _ => mass x,
    fun _ => ⟨div_nonneg sn hx.le, ok x⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_one, div_mul_eq_mul_div]
    exact ((div_le_iff₀ hx).mpr avg).trans budget
  · rw [Fin.sum_univ_one, mul_assoc]
    exact (div_mul_cancel₀ S hx.ne').symm

/-- A positive integral majorant. Both the scalar residual and the
pointwise coefficient bounds are part of the estimate to be proved. -/
def IntegralEstimate (models : ℝ → Model) (F : ℕ) [NeZero F] (β α t δ : ℝ)
    (a d X : ℕ) (z : ℂ) : Prop :=
  ∃ (e R : ℝ) (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
    (P : Ω → Packet) (pref mass : Ω → ℝ),
    Envelope β α t e ∧ Residual F δ d X R ∧
    (∀ x, 0 ≤ pref x ∧ Sized (P x) ∧ scale (P x) ≤ (X:ℝ)^100 ∧
      models e (bare (P x)) (pref x) (mass x)) ∧
    (∀ x, 0 ≤ mass x) ∧ Integrable mass μ ∧ Integrable (fun x => pref x * ‖form (P x)‖^2) μ ∧
    (∫ x, mass x ∂μ) ≤ (X:ℝ)^(t/4) ∧
    (‖z‖ * (log X)^a / X)^8 ≤ 1 + (log X)^(8*a+d) *
       (R + (∫ x, pref x * ‖form (P x)‖^2 ∂μ) + (X:ℝ)^(e+t/2))

theorem integral_to_fixed {models : ℝ → Model} {F : ℕ} [NeZero F]
    {β α t δ y : ℝ} {a d X : ℕ} {z : ℂ} (eq : (y:ℂ) = z)
    (h : IntegralEstimate models F β α t δ a d X z) :
    FixedExtraction models F β α t δ a d X y := by
  obtain ⟨e,R,Ω,m,μ,P,b,w,en,r,ok,mn,mi,fi,budget,u⟩ := h
  rw [←eq,Complex.norm_real,Real.norm_eq_abs] at u
  exact ⟨e,R,_,en,r,fixed_family_of_integral P b w ok mn mi fi budget,u⟩

def WitnessEstimateAt (K : ℕ) (β α t : ℝ) : Prop :=
  ∀ (k : ℕ), K = k+2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    ∀ a : ℕ, ∀ᶠ j : ℕ in atTop, ∃ (d : ℕ) (δ : ℝ), 0<δ ∧ δ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1≤Q → (Q:ℝ) ≤ level α X →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g →
      (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) → MainWeight (level β X) f →
      ∃ _h : NeZero (B none * P), ∃ q ξ : ℝ, Domain β α t q ξ ∧
        ∀ (c : Tuple → ℝ)
          (D : ∀ b, Separated (level (β-c b) X) (level (c b) X) f 0 ⌊level β X⌋₊),
        (∀ b ∈ boxes X j, splitLevel β α t ξ X j b (c b)) →
        IntegralEstimate (Coefficients β α t X) (B none * P) β α t δ a d X
          ((∑ b ∈ boxes X j, ∑ l, ∑ h,
            ∑ z ∈ occurrences B P X ⌊level β X⌋₊ V α t j b, summand X (D b) g l h z) -
            mainTerm B P X V g β f α t)

theorem separation_of_witness {K : ℕ} {β α t : ℝ} (p : Strip β α t)
    (w : WitnessEstimateAt K β α t) : OneDimPoissonMellinSeparationAt K β α t := by
  intro k hk B P sys pos mx a
  filter_upwards [w k hk B P sys pos mx a] with j hj
  obtain ⟨d,δ,dl,du,bud⟩ := hj
  refine ⟨d,δ,dl,du,?_⟩
  filter_upwards [bud,trimmed_occurrences B P p j] with X b h
  intro Q ql qu V g f good dy main
  obtain ⟨nz,q,ξ,hd,u⟩ := b Q ql qu V g f good dy main
  obtain ⟨c,D,he,eq⟩ := h q ξ hd V g f main
  exact ⟨nz,integral_to_fixed eq (u c D he)⟩

theorem packing_of_witness (li : FixedLichtman) (rv : RoughShortTwistVariance)
    (w : WitnessEstimateAt (11*2^100388495) (b11+reserve) (2*δ11+reserve) reserve)
    (v : WitnessEstimateAt (26*2^1783596) (b26+reserve) (2*δ26+reserve) reserve) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M) :=
  packing_of_fixed_separation li rv
    ⟨separation_of_witness exact11.domain w,separation_of_witness exact26.domain v⟩

end
end Erdos287.Scheme18Assembly
