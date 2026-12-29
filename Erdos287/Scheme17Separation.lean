import Erdos287.Scheme17FixedSpectral
import Erdos287.Scheme17PrePoissonPruning

namespace Erdos287.Scheme17Fixed
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme13RootReindex Scheme13LabelResidue Scheme13RootSum Scheme13System
open Scheme13Mertens Scheme13VectorWeight Scheme13GroupLabels Scheme13Decompose
open Scheme13ContractedBridge Scheme13FactorApplication Scheme13EndpointAssumption
open Scheme12AuxModel (Sites)
open Scheme14 Scheme15Rough Scheme11Grouped

open Scheme16Dispersion Scheme17Prune

def FixedFamily (model : Model) (X : ℕ) (t H : ℝ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Packet) (w pref mass : Fin k → ℝ),
    (∀ j, 0 ≤ w j ∧ 0 ≤ pref j ∧ Sized (P j) ∧ scale (P j) ≤ (X:ℝ)^100 ∧
        model (bare (P j)) (pref j) (mass j)) ∧
    (∑ j, w j * mass j) ≤ (X:ℝ)^(t/4) ∧
    H = ∑ j, (w j * pref j) * ‖form (P j)‖^2

theorem fixed_family_charge {model : Model} {X : ℕ} {e t H : ℝ}
    (xp : 0 < X) (pays : Pays model 0 X t e) (h : FixedFamily model X t H) :
    FixedCharge (-e-t/2) X H := by
  obtain ⟨k,P,w,b,m,r,u,hh⟩ := h
  refine ⟨k,P,fun j => w j * b j,fun j => ⟨mul_nonneg (r j).1 (r j).2.1,
    (r j).2.2.1,(r j).2.2.2.1⟩,?_,hh⟩
  have x : (0:ℝ)<X := by exact_mod_cast xp
  calc
    _ ≤ (∑ j, w j * m j) * (X:ℝ)^(e+t/4) := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (pays (bare (P j)) _ _ (bare_valid (r j).2.2.1) (r j).2.2.2.2) (r j).1
    _ ≤ (X:ℝ)^(t/4) * (X:ℝ)^(e+t/4) :=
      mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by rw [← Real.rpow_add x];congr 1;ring

def FixedExtraction (models : ℝ → Model) (F : ℕ) [NeZero F] (β α t δ : ℝ)
    (a d X : ℕ) (z : ℝ) : Prop :=
  ∃ e R S : ℝ, Envelope β α t e ∧ Residual F δ d X R ∧ FixedFamily (models e) X t S ∧
    (|z| * (log X)^a / X)^8 ≤ 1 + (log X)^(8*a+d) * (R + S + (X:ℝ)^(e+t/2))

theorem fixed_large_of_extract {models : ℝ → Model} {F : ℕ} [NeZero F]
    {β α t δ z : ℝ} {a d X : ℕ}
    (xp : 0 < X) (pays : ∀ e, Pays (models e) 0 X t e)
    (ext : FixedExtraction models F β α t δ a d X z) : FixedLarge F β α t δ a d X z := by
  obtain ⟨e,R,S,en,r,f,b⟩ := ext
  exact ⟨e,R,S,en,r,fixed_family_charge xp (pays e) f,b⟩

/-- The high-modulus side only, with the original root and coefficient quantifiers. -/
def OneDimPoissonMellinSeparationAt (K : ℕ) (β α t : ℝ) : Prop :=
  ∀ (k : ℕ), K = k+2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    ∀ a : ℕ, ∀ᶠ j : ℕ in atTop, ∃ (d : ℕ) (δ : ℝ), 0<δ ∧ δ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1≤Q → (Q:ℝ) ≤ level α X →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g →
      (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) → MainWeight (level β X) f →
      ∃ _h : NeZero (B none * P), FixedExtraction (Coefficients β α t X) (B none * P) β α t δ a d X
        (trimmed B P X V g β f α t j)

theorem fixed_high_transfer {K : ℕ} {β α t : ℝ} (p : Strip β α t)
    (li : FixedLichtman) (rv : RoughShortTwistVariance)
    (box : OneDimPoissonMellinSeparationAt K β α t) :
    DistributionLog K β α := by
  intro a k hk B P sys fixed mx
  let _ : NeZero (B none * P) := ⟨by omega⟩
  obtain ⟨j,hj,bd⟩ := ((pre_poisson_pruning sys fixed mx a β α t).and (box k hk B P sys fixed mx a)).exists
  obtain ⟨d,δ,dl,du,h⟩ := bd
  obtain ⟨C,cp,m⟩ := Scheme16Small.unconditional_small_moduli_Z0_bound p sys fixed a
  obtain ⟨D,dp,n⟩ := fixed_large_estimate li rv p (B none * P) dl du a d
  refine ⟨C+(D+1),by positivity,?_⟩
  filter_upwards [h,m,n,hj,eventually_gt_atTop 0] with X ha hb hc hp xp
  intro Q ql qu V g f good dy main
  obtain ⟨_,l⟩ := ha Q ql qu V g f good dy main
  have hh := hc _ (fixed_large_of_extract xp (coefficients_pay p 0 X) l)
  have he := hp V g f good main
  rw [split_identity _ _ _ _ _ _ _ _ _ α t,add_mul,add_div]
  apply (abs_add_le _ _).trans
  apply add_le_add (hb V g f good main)
  rw [add_mul,one_mul,add_div]
  apply le_trans _ (add_le_add hh he)
  apply le_trans _ (abs_add_le _ _)
  rw [trimmed,sub_add_cancel]

/-- The remaining large-block extraction includes uniform truncation,
normalization of the separated transforms, and residual control. -/
def OneDimPoissonMellinSeparation : Prop :=
  OneDimPoissonMellinSeparationAt (11*2^100388495) (b11+reserve) (2*δ11+reserve) reserve ∧
  OneDimPoissonMellinSeparationAt (26*2^1783596) (b26+reserve) (2*δ26+reserve) reserve

theorem dispersion_of_fixed_separation
    (li : FixedLichtman) (rv : RoughShortTwistVariance)
    (box : OneDimPoissonMellinSeparation) :
    DistributionLog (11*2^100388495) (b11+reserve) (2*δ11+reserve) ∧
    DistributionLog (26*2^1783596) (b26+reserve) (2*δ26+reserve) :=
  ⟨fixed_high_transfer exact11.domain li rv box.1,
   fixed_high_transfer exact26.domain li rv box.2⟩

theorem packing_of_fixed_separation
    (li : FixedLichtman) (rv : RoughShortTwistVariance)
    (box : OneDimPoissonMellinSeparation) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M) := by
  obtain ⟨x,y⟩ := dispersion_of_fixed_separation li rv box
  refine ⟨eleven_midpoint_quantity_of_distribution_log ?_ ?_ ?_ ?_ x,
    twenty_six_midpoint_quantity_of_distribution_log ?_ ?_ ?_ ?_ y⟩ <;>
    norm_num [reserve,b11,b26,δ11,δ26]

end
end Erdos287.Scheme17Fixed
