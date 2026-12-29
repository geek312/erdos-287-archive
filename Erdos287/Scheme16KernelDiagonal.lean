import Erdos287.Scheme16KernelSecond
import Erdos287.Scheme16TypeIIDiagonal

/-! The first square in each estimate, with the determinant-zero count in Type II. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

open Scheme16TypeII
variable {β α t X : ℝ} {P : Packet} {R V H Q T : ℕ}

theorem diagonalI (b : TypeIBox β α t X P R H Q) :
    Envelope β α t (2*b.q+b.s-b.m) :=
  ⟨b.q,b.ξ,b.ρ,b.s,b.dom,Or.inl ⟨b.m,3,b.cut,b.len,Or.inl rfl,Or.inl rfl⟩⟩

theorem first_diagonal (b : TypeIBox β α t X P R H Q) {S Z : ℝ}
    (s0 : 0 ≤ S) (z0 : 0 ≤ Z) (ss : S ≤ X^(b.s+b.z)) (zz : Z ≤ X^(1-b.m+b.z)) :
    X^(b.q-1+b.m-2*b.ρ-b.s) * (S*Z*R*H) ≤ X^(2*b.q+b.s-b.m+4*b.z) := by
  have x := zero_lt_one.trans_le b.xp
  have u : Upper X (X^(b.q-1+b.m-2*b.ρ-b.s)) (b.q-1+b.m-2*b.ρ-b.s) :=
    ⟨by positivity,le_rfl⟩
  have c : Upper X S (b.s+b.z) := ⟨s0,ss⟩
  have d : Upper X Z (1-b.m+b.z) := ⟨z0,zz⟩
  have r : Upper X (R:ℝ) (b.ρ+b.z) := ⟨by positivity,b.rhi⟩
  have h : Upper X (H:ℝ) (b.q+b.ξ-b.m+b.z) := ⟨by positivity,b.hhi⟩
  have a := u.mul b.xp (((c.mul b.xp d).mul b.xp r).mul b.xp h)
  exact (a.mono b.xp (f:=2*b.q+b.s-b.m+4*b.z) (by linarith only [b.cut.2.2])).2

theorem second_diagonal (b : TypeIIBox β α t X P V H)
    (vp : 0 < V) (hp : 0 < H) (qp : 0 < Q)
    (rhi : (R:ℝ) ≤ X^(b.ρ+b.z)) (thi : (T:ℝ) ≤ X^(b.ν-b.s+b.z))
    (qlo : X^(b.q-b.z) ≤ (Q:ℝ))
    (S : Finset Entry) (rows : ∀ x ∈ S, Box V H T x ∧ x.h*x.m = x.k*x.n ∧ Q ∣ x.t) :
    X^(3*b.q+(b.ν-b.s)-2*b.ρ-3*b.ν) * ((R:ℝ)^2*V*S.card) ≤
      (1+log V)^2*(1+log H)^2 * X^(2*b.q+2*(b.ν-b.s)+b.h-b.ν+7*b.z) := by
  let y := 3*b.q+(b.ν-b.s)-2*b.ρ-3*b.ν
  have x := zero_lt_one.trans_le b.xp
  have a : Upper X (X^y) y := ⟨by positivity,le_rfl⟩
  have r : Upper X (R:ℝ) (b.ρ+b.z) := ⟨by positivity,rhi⟩
  have w : Upper X (T:ℝ) (b.ν-b.s+b.z) := ⟨by positivity,thi⟩
  have v : Upper X (V:ℝ) (b.ν+b.z) := ⟨by positivity,b.vhi⟩
  have h : Upper X (H:ℝ) (b.h+b.z) := ⟨by positivity,b.hhi⟩
  have l := ((w.mul b.xp (reciprocal b.xp qlo)).mul b.xp v).mul b.xp h
  have m := a.mul b.xp (((r.pow b.xp 2).mul b.xp v).mul b.xp l)
  norm_num only [Nat.cast_ofNat] at m
  have g := m.mono b.xp (f:=2*b.q+2*(b.ν-b.s)+b.h-b.ν+7*b.z)
    (by unfold y;linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (diagonal_count qp vp hp S rows) (by positivity : 0 ≤ (R:ℝ)^2*V)) a.1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g.2
    (show 0 ≤ (1+log V)^2*(1+log H)^2 by positivity))
  exact le_of_eq (by ring)

end
end Erdos287.Scheme16Kernel
