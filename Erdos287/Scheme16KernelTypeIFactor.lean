import Erdos287.Scheme16KernelPacket

/-! Type I kernel exponents at the original spectral parameter 7/32. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

variable {β α t X A : ℝ} {P : Packet} {R H Q : ℕ} {a : ℕ → ℝ}

theorem upper_side (p : Strip β α t) (b : TypeIBox β α t X P R H Q) :
    b.s ≤ b.m ∧ b.s ≤ 1-b.m+b.z ∧ b.q+b.ξ-b.m ≤ b.ρ := by
  have t0 := p.tp
  obtain ⟨_,_,_,d,e,_⟩ := long_box p b.q b.ξ b.ρ b.s b.m 3 b.dom b.cut b.len
    (Or.inl rfl)
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast b.hp
  have h := slack_bound b.xp b.two (h1.trans b.hhi)
  have z := b.cut.2.2
  have q := b.dom.1
  exact ⟨by linarith,by linarith,by linarith⟩

theorem typeI_kernel (p : Strip β α t) (valid : Valid a P) (b : TypeIBox β α t X P R H Q) :
    Upper X (kernel P)
      (exponent b.q b.ξ b.ρ b.s b.m-gamma b.ξ b.m*b.q+2+8*b.z+3*b.z) := by
  obtain ⟨c,d,u,v,w,_⟩ := valid
  have C : Upper X P.C (b.s+b.z) := ⟨zero_le_one.trans c,b.c⟩
  have D : Upper X P.D (1-b.m+b.z) := ⟨zero_le_one.trans d,b.d⟩
  have U : Upper X P.U b.z := ⟨zero_le_one.trans u,b.u⟩
  have V : Upper X P.V (2*b.ρ+b.z) := ⟨zero_le_one.trans v,b.v⟩
  have W : Upper X P.W (2*b.ρ+b.s-b.m+b.z) := ⟨zero_le_one.trans w,b.w⟩
  obtain ⟨sm,sv,_⟩ := upper_side p b
  have zp := b.slack
  have B := (W.mono b.xp (by linarith : 2*b.ρ+b.s-b.m+b.z ≤ b.z+(2*b.ρ+b.z))).add
    b.xp b.two (U.mul b.xp V)
  have L := (C.mono b.xp (by linarith : b.s+b.z ≤ 1-b.m+b.z+b.z)).add
    b.xp b.two (D.mul b.xp U)
  let g := gamma b.ξ b.m
  let y := g*b.q+4*b.ρ+b.s-1-b.m
  let j := y+(7/32)*(2*b.s-2*b.ρ)
  let f := g*b.q+2*b.ρ+b.s-3*b.m
  have yb : y ≤ max y (max j f) := le_max_left _ _
  have jb : j ≤ max y (max j f) := (le_max_left _ _).trans (le_max_right _ _)
  have fb : f ≤ max y (max j f) := (le_max_right _ _).trans (le_max_right _ _)
  refine packet_upper b.xp b.two C D U V W B L ?_ ?_ ?_ ?_
  all_goals
    unfold exponent
    try unfold θ
    dsimp only [y,j,f,g] at *
    linarith

end
end Erdos287.Scheme16Kernel
