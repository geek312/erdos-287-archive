import Erdos287.Scheme16LongNorm

namespace Erdos287.Scheme16Long
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 1250000

/-- A common residue represented in [0,D) and two signed quotients. -/
@[ext] structure Source where
  a : ℕ
  b : ℕ
  chi : ℕ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def left (D : ℕ) (x : Source) : ℤ := (x.chi:ℤ) * x.a + D*x.y
def right (D : ℕ) (x : Source) : ℤ := (x.chi:ℤ) * x.b + D*x.z
def determinant (x : Source) : ℤ := x.y*x.b-x.z*x.a

def encode (D H : ℕ) (x : Source) : Entry :=
  ⟨x.a,x.b,(left D x+H).toNat,(right D x+H).toNat,(determinant x).toNat⟩

structure Signed (R H D : ℕ) (x : Source) : Prop where
  ar : x.a ∈ Icc 1 R
  br : x.b ∈ Icc 1 R
  unit : D.Coprime x.a
  canonical : x.chi < D
  h : |left D x| ≤ H
  k : |right D x| ≤ H
  positive : 0 < determinant x

variable {R H D : ℕ} {x y : Source}

theorem coordinates (s : Signed R H D x) :
    ((encode D H x).h:ℤ) - H = left D x ∧ ((encode D H x).k:ℤ) - H = right D x ∧
    ((encode D H x).z:ℤ) = determinant x := by
  have a := (abs_le.mp s.h).1
  have b := (abs_le.mp s.k).1
  have c := s.positive
  unfold encode
  dsimp
  omega

theorem encoded_row (s : Signed R H D x) : Row R H D (encode D H x) := by
  obtain ⟨u,v,w⟩ := coordinates s
  obtain ⟨l,r⟩ := mem_Icc.mp s.ar
  obtain ⟨p,q⟩ := mem_Icc.mp s.br
  have h := s.positive
  exact row_of_signed l p r q (by omega) s.unit x.chi x.y x.z u v
    (u.symm ▸ s.h) (v.symm ▸ s.k) w

theorem encode_inj (s : Signed R H D x) (t : Signed R H D y)
    (eq : encode D H x = encode D H y) : x = y := by
  have a : x.a = y.a := congrArg Entry.a eq
  have b : x.b = y.b := congrArg Entry.b eq
  have l := (coordinates s).1
  have r := (coordinates s).2.1
  rw [eq,(coordinates t).1,left,left,a] at l
  rw [eq,(coordinates t).2.1,right,right,b] at r
  have e : y.chi*y.a ≡ x.chi*y.a [MOD D] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    refine ⟨y.y-x.y,?_⟩
    push_cast
    linarith
  have c : y.chi = x.chi := by
    have g := Nat.ModEq.cancel_right_of_coprime t.unit e
    change y.chi%D=x.chi%D at g
    rwa [Nat.mod_eq_of_lt t.canonical,Nat.mod_eq_of_lt s.canonical] at g
  rw [c] at l r
  have dp : (D:ℤ) ≠ 0 := by have := s.canonical;omega
  exact Source.ext a b c.symm (mul_left_cancel₀ dp (add_left_cancel l.symm))
    (mul_left_cancel₀ dp (add_left_cancel r.symm))

end
end Erdos287.Scheme16Long
