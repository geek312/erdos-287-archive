import Erdos287.Scheme15MomentTransfer
import Erdos287.Scheme15SmallCauchy

/-! The two analytic estimates act on unestimated Fourier data. The remaining
hypothesis includes the Poisson extraction, with its Cauchy costs, uniform
in the two signed coefficient arrays. It is not proved by the finite identities. -/
namespace Erdos287.Scheme15Spectral
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000
open Scheme13RootReindex Scheme13LabelResidue Scheme13RootSum Scheme13System
open Scheme13Mertens Scheme13VectorWeight Scheme13GroupLabels Scheme13Decompose
open Scheme13ContractedBridge Scheme13FactorApplication Scheme13EndpointAssumption
open Scheme12AuxModel (Sites)
open Scheme14 Scheme15Poly
open scoped Classical

open Scheme15Rough Scheme11Grouped

def BoxFourierSeparationAt (K : ℕ) (β α t : ℝ) : Prop :=
  ∀ (k : ℕ), K = k+2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    ∀ a : ℕ, ∃ (d : ℕ) (A : ℕ → ℝ) (δ : ℝ), 0<δ ∧ δ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1≤Q → (Q:ℝ) ≤ level α X →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g →
      (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) → MainWeight (level β X) f →
      WeightedSmall α a d X (splitBlock B none (some none) P X V g β f true α t) ∧
      ∃ _h : NeZero (B none * P),
        Large (B none * P) A β α t δ a d X (splitBlock B none (some none) P X V g β f false α t)

theorem transfer {K : ℕ} {β α t : ℝ} (p : Strip β α t)
    (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (box : BoxFourierSeparationAt K β α t) :
    DistributionLog K β α := by
  intro a k hk B P sys fixed mx
  let _ : NeZero (B none * P) := ⟨by omega⟩
  obtain ⟨d,A,δ,dl,du,h⟩ := box k hk B P sys fixed mx a
  obtain ⟨C,cp,m⟩ := small_bv p.ap a d
  obtain ⟨D,dp,n⟩ := large_estimate li rv p (B none * P) A dl du a d
  refine ⟨C+D,add_pos cp dp,?_⟩
  filter_upwards [h,m,n] with X ha hb hc
  intro Q ql qu V g f good dy main
  obtain ⟨s,_,l⟩ := ha Q ql qu V g f good dy main
  rw [split_identity _ _ _ _ _ _ _ _ _ α t,add_mul,add_div]
  exact (abs_add_le _ _).trans (add_le_add (hb _ (pre_cauchy s)) (hc _ l))

def reserve : ℝ := 1/10^15

def BoxFourierSeparation : Prop :=
  BoxFourierSeparationAt (11*2^100388495) (b11+reserve) (2*δ11+reserve) reserve ∧
  BoxFourierSeparationAt (26*2^1783596) (b26+reserve) (2*δ26+reserve) reserve

theorem dispersion_of_spectral_and_variance
    (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (box : BoxFourierSeparation) :
    DistributionLog (11*2^100388495) (b11+reserve) (2*δ11+reserve) ∧
    DistributionLog (26*2^1783596) (b26+reserve) (2*δ26+reserve) :=
  ⟨transfer exact11.domain li rv box.1,transfer exact26.domain li rv box.2⟩

theorem midpoint_counts
    (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (box : BoxFourierSeparation) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M) := by
  obtain ⟨x,y⟩ := dispersion_of_spectral_and_variance li rv box
  refine ⟨eleven_midpoint_quantity_of_distribution_log ?_ ?_ ?_ ?_ x,
    twenty_six_midpoint_quantity_of_distribution_log ?_ ?_ ?_ ?_ y⟩ <;>
    norm_num [reserve,b11,b26,δ11,δ26]

end
end Erdos287.Scheme15Spectral
