import Erdos287.Scheme16SignedCharge
import Erdos287.Scheme16ShortCharge
import Erdos287.Scheme16HighTransfer
import Erdos287.Scheme16DivForms
import Erdos287.Scheme16KernelDiagonal

namespace Erdos287.Scheme16Dispersion
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme16Kernel Scheme14 Scheme15Rough Scheme16TypeII

theorem typeI_diagonal {β α t X : ℝ} {P : Packet} {R H Q : ℕ}
    (b : TypeIBox β α t X P R H Q) {S Z : ℝ} (s0 : 0 ≤ S) (z0 : 0 ≤ Z)
    (ss : S ≤ X^(b.s+b.z)) (zz : Z ≤ X^(1-b.m+b.z))
    (D : Finset Entry) (rows : ∀ x ∈ D, Box R H 1 x ∧ x.h*x.m = x.k*x.n) :
    X^(b.q-1+b.m-2*b.ρ-b.s) * (S*Z*D.card) ≤
      X^(2*b.q+b.s-b.m+4*b.z)*(1+log R)^2*(1+log H)^2 := by
  have xp := zero_lt_one.trans_le b.xp
  have cnt := diagonal_count (T:=1) (q:=1) one_pos b.rp b.hp D
    (fun x hx => ⟨(rows x hx).1,(rows x hx).2,one_dvd _⟩)
  rw [Nat.cast_one,div_one,one_mul] at cnt
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cnt
    (mul_nonneg s0 z0)) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (first_diagonal b s0 z0 ss zz)
      (sq_nonneg (1+log R))) (sq_nonneg (1+log H)))
  ring

def Coefficients (β α t : ℝ) (X : ℕ) (e : ℝ) : Model :=
  fun P pref mass => SignedRows β α t X e P pref mass ∨ ShortRows β α t X e P pref mass

theorem coefficients_pay {β α t : ℝ} (p : Strip β α t) (a : ℕ → ℝ) (X : ℕ) (e : ℝ) :
    Pays (Coefficients β α t X e) a X t e := by
  rintro P pref mass v (l|s)
  · exact signed_pays p P pref mass v l
  · exact short_pays p P pref mass v s

def SmoothPoissonMellinAt (K : ℕ) (β α t : ℝ) : Prop :=
  HighBoxes (Coefficients β α t) K β α t

/-- The remaining large-block extraction includes uniform truncation,
normalization of the separated transforms, and residual control. -/
def SmoothPoissonMellinBox : Prop :=
  SmoothPoissonMellinAt (11*2^100388495) (b11+reserve) (2*δ11+reserve) reserve ∧
  SmoothPoissonMellinAt (26*2^1783596) (b26+reserve) (2*δ26+reserve) reserve

theorem dispersion_of_poisson_mellin_spectral_variance
    (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (box : SmoothPoissonMellinBox) :
    DistributionLog (11*2^100388495) (b11+reserve) (2*δ11+reserve) ∧
    DistributionLog (26*2^1783596) (b26+reserve) (2*δ26+reserve) :=
  ⟨high_transfer exact11.domain li rv (coefficients_pay exact11.domain) box.1,
   high_transfer exact26.domain li rv (coefficients_pay exact26.domain) box.2⟩

theorem packing_of_poisson_mellin_spectral_variance
    (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (box : SmoothPoissonMellinBox) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M) := by
  obtain ⟨x,y⟩ := dispersion_of_poisson_mellin_spectral_variance li rv box
  refine ⟨eleven_midpoint_quantity_of_distribution_log ?_ ?_ ?_ ?_ x,
    twenty_six_midpoint_quantity_of_distribution_log ?_ ?_ ?_ ?_ y⟩ <;>
    norm_num [reserve,b11,b26,δ11,δ26]

end
end Erdos287.Scheme16Dispersion
