import Erdos287.Scheme16KernelUpper

/-! The four monomials in the Lichtman kernel are estimated separately. -/
namespace Erdos287.Scheme16Kernel
open Finset Real Filter Scheme15Poly Scheme15Spectral
noncomputable section
set_option maxHeartbeats 2400000

variable {X z c d u v w b f k : ℝ} {P : Packet}

theorem packet_upper (x : 1 ≤ X) (two : 2 ≤ X^z)
    (C : Upper X P.C c) (D : Upper X P.D d) (U : Upper X P.U u)
    (V : Upper X P.V v) (W : Upper X P.W w)
    (B : Upper X (P.W+P.U*P.V) b) (F : Upper X (P.C+P.D*P.U) f)
    (reg : c+v+b+f ≤ k)
    (unit : w+u+v ≤ k)
    (exceptional : c+v+(c+d+u*(1/2))*(2*θ)+b*(1-θ)+f*(1-2*θ) ≤ k)
    (tail : d*2+w+u ≤ k) :
    Upper X (kernel P) (k+3*z) := by
  have a := ((((C.mul x V).mul x B).mul x F).mono x reg)
  have a' := ((W.mul x U).mul x V).mono x unit
  have h := ((C.mul x D).mul x (U.sqrt x)).real x
    (show 0 ≤ 2*θ by norm_num [θ])
  have g := B.real x (show 0 ≤ 1-θ by norm_num [θ])
  have r := F.real x (show 0 ≤ 1-2*θ by norm_num [θ])
  have e := ((((C.mul x V).mul x h).mul x g).mul x r).mono x exceptional
  have l := ((D.pow x 2).mul x W).mul x U
  norm_num only [Nat.cast_ofNat] at l
  have l' := l.mono x tail
  have zp : 0 ≤ z := slack_bound x two (one_le_two.trans two)
  exact (((a.add x two a').add x two (e.mono x (by linarith))).add x two
    (l'.mono x (by linarith))).mono x (by linarith)

end
end Erdos287.Scheme16Kernel
