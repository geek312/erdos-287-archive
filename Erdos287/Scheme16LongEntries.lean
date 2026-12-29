import Erdos287.Scheme15Lichtman
import Erdos287.Scheme16DivHarmonic

namespace Erdos287.Scheme16Long
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 1250000

/-- First and second denominators, translated signed frequencies
in [0,2H] and the positive determinant after division by D. -/
@[ext] structure Entry where
  a : ℕ
  b : ℕ
  h : ℕ
  k : ℕ
  z : ℕ
  deriving DecidableEq

def pair (x : Entry) := (x.a,x.b)

def key (A u l : ℕ) (x : Entry) : ℕ × ℕ × ℕ :=
  (2*A*x.z,u,l^2*(x.a*x.b))

structure Row (R H D : ℕ) (x : Entry) : Prop where
  ap : 0 < x.a
  bp : 0 < x.b
  ar : x.a ≤ R
  br : x.b ≤ R
  hh : x.h ≤ 2*H
  kh : x.k ≤ 2*H
  zp : 0 < x.z
  cop : D.Coprime x.a
  law : x.h*x.b + H*x.a = x.k*x.a + H*x.b + D*x.z

def tau (a : ℕ) : ℝ := a.divisors.card

theorem tau_nn (a : ℕ) : 0 ≤ tau a := Nat.cast_nonneg _

variable {x y : Entry} {R H D A u l : ℕ}

theorem row_of_signed (hp : 0 < x.a) (bp : 0 < x.b) (ar : x.a ≤ R) (br : x.b ≤ R)
    (hz : 0 < x.z) (cop : D.Coprime x.a)
    (χ y₁ y₂ : ℤ)
    (h₁ : (x.h:ℤ) - H = χ*x.a + D*y₁) (h₂ : (x.k:ℤ) - H = χ*x.b + D*y₂)
    (b₁ : |(x.h:ℤ)-H| ≤ H) (b₂ : |(x.k:ℤ)-H| ≤ H)
    (w : (x.z:ℤ) = y₁*x.b - y₂*x.a) : Row R H D x := by
  refine ⟨hp,bp,ar,br,?_,?_,hz,cop,?_⟩
  · have := (abs_le.mp b₁).2;omega
  · have := (abs_le.mp b₂).2;omega
  · zify
    linear_combination (x.b:ℤ)*h₁ - (x.a:ℤ)*h₂ - (D:ℤ)*w

theorem bucket {a b d : ℕ} (u : a ≡ b [MOD d]) (v : a/d=b/d) : a=b := by
  have eq := Nat.mod_add_div a d
  rwa [show a%d=b%d from u,v,Nat.mod_add_div,eq_comm] at eq

theorem same_pair {x y : Entry} (h : pair x = pair y) : x.a = y.a ∧ x.b = y.b :=
  Prod.mk.inj h

theorem class_inj (dp : 0 < D) (r : Row R H D x) (s : Row R H D y)
    (pair_eq : pair x = pair y) (e : (x.h,x.k/D) = (y.h,y.k/D)) : x = y := by
  obtain ⟨a,b⟩ := same_pair pair_eq
  obtain ⟨h,c⟩ := Prod.mk.inj e
  have l := r.law
  rw [a,b,h] at l
  have eq : x.k*y.a + H*y.b ≡ y.k*y.a + H*y.b [MOD D] := by
    apply Nat.ModEq.trans (b:=y.h*y.b+H*y.a)
    · rw [l]
      exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm
    · rw [s.law]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have g : x.k = y.k := bucket (Nat.ModEq.cancel_right_of_coprime s.cop
    (Nat.ModEq.add_right_cancel' _ eq)) c
  rw [g] at l
  exact Entry.ext a b h g (Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel (l.symm.trans s.law)))

end
end Erdos287.Scheme16Long
