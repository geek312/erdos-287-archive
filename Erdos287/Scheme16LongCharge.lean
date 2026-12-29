import Erdos287.Scheme16KernelTypeI
import Erdos287.Scheme16PacketTransfer
import Erdos287.Scheme16LongNorm

namespace Erdos287.Scheme16Dispersion
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme16Kernel Scheme16Long

def LongRows (β α t : ℝ) (X : ℕ) (e : ℝ) : Model := fun P pref mass =>
  ∃ (R H Q D A u l : ℕ) (Z : ℝ) (S : Finset Entry) (b : TypeIBox β α t X P R H Q),
    Q ≤ D ∧ 0 < A ∧ 0 < l ∧ (∀ x ∈ S, Row R H D x) ∧
    Generated P S (key A u l) Z ∧
    pref = prefactor X b.q b.ρ b.s b.m ∧ mass = 24*Z^2*(1+log R)^8 ∧
    exponent b.q b.ξ b.ρ b.s b.m ≤ e ∧ 18*b.z ≤ t/4

theorem long_pays {β α t : ℝ} {a : ℕ → ℝ} {X : ℕ} {e : ℝ} (p : Strip β α t) :
    Pays (LongRows β α t X e) a X t e := by
  intro P pref mass valid rows
  obtain ⟨R,H,Q,D,A,u,l,Z,S,b,qd,ap,lp,all,gen,rfl,rfl,h,m⟩ := rows
  have n := typeI_discrete_L2_norm P S Z b.rp b.hp b.qp qd ap lp all gen.bound
  refine (typeI_cost p valid b n).trans ?_
  unfold cost
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le b.xp (add_le_add h m)) (by positivity)

end
end Erdos287.Scheme16Dispersion
