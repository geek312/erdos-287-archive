import Erdos287.Scheme16KernelTypeII
import Erdos287.Scheme16PacketTransfer
import Erdos287.Scheme16TypeIINorm

namespace Erdos287.Scheme16Dispersion
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme16TypeII Scheme16Kernel

def ShortRows (β α t : ℝ) (X : ℕ) (e : ℝ) : Model := fun P pref mass =>
  ∃ (V H T A r : ℕ) (Z : ℝ) (S : Finset Entry) (b : TypeIIBox β α t X P V H),
    0 < A ∧ 0 < r ∧ 0 < V ∧ 0 < H ∧ 0 < T ∧ T*H ≤ V ∧
    (∀ x ∈ S, Off V H T x) ∧ (∀ x ∈ S, H ≤ 2*x.n) ∧
    Generated P S (key A r) Z ∧
    pref = prefactorII X b.q b.ρ b.s b.ν ∧ mass = 16*Z^2*(1+log V)^38 ∧
    exponentII b.q b.ρ b.s b.ν b.h ≤ e ∧ 18*b.z ≤ t/4

theorem short_pays {β α t : ℝ} {a : ℕ → ℝ} {X : ℕ} {e : ℝ} (p : Strip β α t) :
    Pays (ShortRows β α t X e) a X t e := by
  intro P pref mass valid rows
  obtain ⟨V,H,T,A,r,Z,S,b,ap,rp,vp,hp,tp,th,all,lower,gen,rfl,rfl,h,m⟩ := rows
  have n := typeII_discrete_L2_norm P ap rp vp hp tp th all lower gen.bound
  refine (typeII_cost p valid b n).trans ?_
  have ne := envelope_le p (envelopeII b)
  have tp' := p.tp
  unfold costII
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le b.xp (by linarith)) (by positivity)

end
end Erdos287.Scheme16Dispersion
