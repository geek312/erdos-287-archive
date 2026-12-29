import Erdos287.Scheme16KernelSecond

/-! Explicit Type II spectral cost for a packet with the discrete determinant-line norm. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

variable {β α t X C : ℝ} {P : Packet} {V H : ℕ} {a : ℕ → ℝ}

theorem typeII_kernel (p : Strip β α t) (valid : Valid a P)
    (b : TypeIIBox β α t X P V H) :
    Upper X (kernel P) (max (2*b.q+2*b.ρ+5*b.ν) (b.q+3*b.ρ+4*b.ν)+8*b.z+3*b.z) := by
  obtain ⟨c,d,u,v,w,_⟩ := valid
  have c₀ : Upper X P.C (b.ρ+b.ν+b.z) := ⟨zero_le_one.trans c,b.c⟩
  have d₀ : Upper X P.D (b.ρ+b.z) := ⟨zero_le_one.trans d,b.d⟩
  have u₀ : Upper X P.U (b.q+2*b.ν+b.z) := ⟨zero_le_one.trans u,b.u⟩
  have v₀ : Upper X P.V b.z := ⟨zero_le_one.trans v,b.v⟩
  have w₀ : Upper X P.W (2*b.ν-b.s+b.h+b.z) := ⟨zero_le_one.trans w,b.w⟩
  obtain ⟨rp,_,_,_,_,_,_,hh,_⟩ := short_box p b.q b.ξ b.ρ b.s b.ν b.h b.dom
    b.low b.high b.cut b.freq
  have a₀ := ((early p).2.2.2.2.2 b.q b.ξ b.dom).2.1
  have np : 0 ≤ b.ν := by linarith only [a₀,b.low]
  have qp := b.dom.1
  have tp := p.tp
  have zp := b.slack
  have B := (w₀.mono b.xp (by linarith :
    2*b.ν-b.s+b.h+b.z ≤ b.q+2*b.ν+b.z+b.z)).add b.xp b.two (u₀.mul b.xp v₀)
  have L := (c₀.mono b.xp (by linarith :
    b.ρ+b.ν+b.z ≤ b.ρ+b.z+(b.q+2*b.ν+b.z))).add b.xp b.two (d₀.mul b.xp u₀)
  have m := le_max_left (2*b.q+2*b.ρ+5*b.ν) (b.q+3*b.ρ+4*b.ν)
  have n := le_max_right (2*b.q+2*b.ρ+5*b.ν) (b.q+3*b.ρ+4*b.ν)
  refine packet_upper b.xp b.two c₀ d₀ u₀ v₀ w₀ B L ?_ ?_ ?_ ?_
  all_goals
    try unfold θ
    linarith only [rp,hh,np,qp,tp,zp,m,n]

theorem typeII_cost (p : Strip β α t) (valid : Valid a P)
    (b : TypeIIBox β α t X P V H)
    (n : normSq P ≤ 16*C^2*(V:ℝ)^2*(H:ℝ)^2*(1+Real.log V)^38) :
    prefactorII X b.q b.ρ b.s b.ν * (kernel P * normSq P) ≤
      costII X C V b.q b.ρ b.s b.ν b.h b.z := by
  have x := zero_lt_one.trans_le b.xp
  have r := typeII_kernel p valid b
  have f : Upper X (prefactorII X b.q b.ρ b.s b.ν) (2*(3*b.q+(b.ν-b.s)-2*b.ρ-3*b.ν)) :=
    ⟨by unfold prefactorII; positivity,le_rfl⟩
  have v : Upper X (V:ℝ) (b.ν+b.z) := ⟨by positivity,b.vhi⟩
  have h : Upper X (H:ℝ) (b.h+b.z) := ⟨by positivity,b.hhi⟩
  have u := (v.pow b.xp 2).mul b.xp (h.pow b.xp 2)
  norm_num only [Nat.cast_ofNat] at u
  have m := le_max_left (5*b.q+(b.ν-b.s)+b.ν/2+b.h-b.ρ)
    (9*b.q/2+(b.ν-b.s)+b.h-b.ρ/2)
  have l := le_max_right (5*b.q+(b.ν-b.s)+b.ν/2+b.h-b.ρ)
    (9*b.q/2+(b.ν-b.s)+b.h-b.ρ/2)
  have g := (f.mul b.xp (r.mul b.xp u)).mono b.xp
    (f:=2*exponentII b.q b.ρ b.s b.ν b.h+18*b.z) (by
      unfold exponentII
      rcases max_choice (2*b.q+2*b.ρ+5*b.ν) (b.q+3*b.ρ+4*b.ν) with e|e <;>
        linarith only [e,b.dom.1,b.slack,m,l])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n r.1) f.1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g.2
    (show 0 ≤ 16*C^2*(1+log V)^38 by positivity))
  exact le_of_eq (by ring)

end
end Erdos287.Scheme16Kernel
