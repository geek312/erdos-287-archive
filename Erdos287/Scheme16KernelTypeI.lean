import Erdos287.Scheme16KernelTypeIFactor

/-! Multiplying the Type I norm by the packet kernel and by the fourth-power prefactor. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

variable {β α t X A : ℝ} {P : Packet} {R H Q : ℕ} {a : ℕ → ℝ}

theorem typeI_reciprocal (b : TypeIBox β α t X P R H Q) :
    Upper X (1/(Q:ℝ)+1/(H:ℝ)) ((gamma b.ξ b.m-4)*b.q+2*b.z) := by
  have a := reciprocal b.xp b.qlo
  have n := reciprocal b.xp b.hlo
  have zp := b.slack
  unfold gamma
  split
  · have a' : 1 ≤ (Q:ℝ) := by exact_mod_cast b.qp
    have n' : 1 ≤ (H:ℝ) := by exact_mod_cast b.hp
    have g := reciprocal b.xp (by simpa using a' : X^(0:ℝ) ≤ Q)
    have j := reciprocal b.xp (by simpa using n' : X^(0:ℝ) ≤ H)
    exact (g.add b.xp b.two j).mono b.xp (by linarith)
  · have u := n.mono b.xp (by linarith : -(b.q+b.ξ-b.m-b.z) ≤ -(b.q-b.z))
    exact (a.add b.xp b.two u).mono b.xp (by linarith)

theorem typeI_shape (p : Strip β α t) (b : TypeIBox β α t X P R H Q) :
    Upper X (((R:ℝ)^2*H^2 + R*H^3)*(1/(Q:ℝ)+1/(H:ℝ)))
      (2*b.ρ+2*(b.q+b.ξ-b.m)+(gamma b.ξ b.m-4)*b.q+7*b.z) := by
  have r : Upper X (R:ℝ) (b.ρ+b.z) := ⟨by positivity,b.rhi⟩
  have h : Upper X (H:ℝ) (b.q+b.ξ-b.m+b.z) := ⟨by positivity,b.hhi⟩
  have u := (r.pow b.xp 2).mul b.xp (h.pow b.xp 2)
  have v := r.mul b.xp (h.pow b.xp 3)
  norm_num only [Nat.cast_ofNat] at u v
  have l := (upper_side p b).2.2
  have c := v.mono b.xp (by linarith :
    b.ρ+b.z+(b.q+b.ξ-b.m+b.z)*3 ≤ (b.ρ+b.z)*2+(b.q+b.ξ-b.m+b.z)*2)
  exact ((u.add b.xp b.two c).mul b.xp (typeI_reciprocal b)).mono b.xp (by linarith)

theorem typeI_cost (p : Strip β α t) (valid : Valid a P) (b : TypeIBox β α t X P R H Q)
    (n : normSq P ≤ A^2 * (24 * ((R:ℝ)^2*H^2 + R*H^3)*(1/(Q:ℝ)+1/(H:ℝ)) *
      (1+Real.log R)^8)) :
    prefactor X b.q b.ρ b.s b.m * (kernel P * normSq P) ≤
      cost X A R b.q b.ξ b.ρ b.s b.m b.z := by
  have x := zero_lt_one.trans_le b.xp
  have r := typeI_kernel p valid b
  have f : Upper X (prefactor X b.q b.ρ b.s b.m) (2*(b.q-1+b.m-2*b.ρ-b.s)) :=
    ⟨by unfold prefactor; positivity,le_rfl⟩
  have g := (f.mul b.xp (r.mul b.xp (typeI_shape p b))).mono b.xp
    (f:=exponent b.q b.ξ b.ρ b.s b.m+18*b.z)
    (by linarith only [b.cut.2.2])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n r.1) f.1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g.2
    (show 0 ≤ 24*A^2*(1+log R)^8 by positivity))
  exact le_of_eq (by ring)

end
end Erdos287.Scheme16Kernel
