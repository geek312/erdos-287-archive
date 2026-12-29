import Erdos287.Scheme16PacketTransfer

namespace Erdos287.Scheme16Dispersion
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme13RootReindex Scheme13LabelResidue Scheme13RootSum Scheme13System
open Scheme13Mertens Scheme13VectorWeight Scheme13GroupLabels Scheme13Decompose
open Scheme13ContractedBridge Scheme13FactorApplication Scheme13EndpointAssumption
open Scheme12AuxModel (Sites)
open Scheme14 Scheme15Rough Scheme11Grouped

/-- The high-modulus side only, with the original root and coefficient quantifiers. -/
def HighBoxes (models : ℕ → ℝ → Model) (K : ℕ) (β α t : ℝ) : Prop :=
  ∀ (k : ℕ), K = k+2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    ∀ a : ℕ, ∃ (d : ℕ) (A : ℕ → ℝ) (δ : ℝ), 0<δ ∧ δ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1≤Q → (Q:ℝ) ≤ level α X →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g →
      (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) → MainWeight (level β X) f →
      ∃ _h : NeZero (B none * P), Extraction (models X) (B none * P) A β α t δ a d X
        (splitBlock B none (some none) P X V g β f false α t)

theorem high_transfer {models : ℕ → ℝ → Model} {K : ℕ} {β α t : ℝ} (p : Strip β α t)
    (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (pays : ∀ A X e, Pays (models X e) A X t e)
    (box : HighBoxes models K β α t) :
    DistributionLog K β α := by
  intro a k hk B P sys fixed mx
  let _ : NeZero (B none * P) := ⟨by omega⟩
  obtain ⟨d,A,δ,dl,du,h⟩ := box k hk B P sys fixed mx a
  obtain ⟨C,cp,m⟩ := Scheme16Small.unconditional_small_moduli_Z0_bound p sys fixed a
  obtain ⟨D,dp,n⟩ := large_estimate li rv p (B none * P) A dl du a d
  refine ⟨C+D,add_pos cp dp,?_⟩
  filter_upwards [h,m,n,eventually_gt_atTop 0] with X ha hb hc xp
  intro Q ql qu V g f good dy main
  obtain ⟨_,l⟩ := ha Q ql qu V g f good dy main
  rw [split_identity _ _ _ _ _ _ _ _ _ α t,add_mul,add_div]
  exact (abs_add_le _ _).trans (add_le_add (hb V g f good main)
    (hc _ (large_of_extract xp (pays A X) l)))

end
end Erdos287.Scheme16Dispersion
