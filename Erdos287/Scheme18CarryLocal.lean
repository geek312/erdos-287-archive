import Erdos287.Scheme16EndpointRows
import Erdos287.Scheme4ModularSubsets

namespace Erdos287.Scheme18Global
open Finset Scheme14 Scheme16Extension Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {p : ℕ} {x y : ℚ} {A : Finset ℕ}

/-- Integrality at p and reduction via the reduced denominator. -/
def Regular (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

def residue (p : ℕ) (x : ℚ) : ZMod p := (x.num : ZMod p) * (x.den : ZMod p)⁻¹

theorem Regular.add (hp : p.Prime) (u : Regular p x) (v : Regular p y) :
    Regular p (x+y) :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim u v

theorem Regular.sub (hp : p.Prime) (u : Regular p x) (v : Regular p y) :
    Regular p (x-y) :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd x y))).elim u v

theorem Regular.mul (hp : p.Prime) (u : Regular p x) (v : Regular p y) :
    Regular p (x*y) :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim u v

theorem regular_nat (hp : p.Prime) (n : ℕ) : Regular p (n:ℚ) := by
  rw [Regular,Rat.den_natCast];exact hp.not_dvd_one

theorem Regular.nonzero (u : Regular p x) : (x.den : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp u

theorem residue_add (hp : p.Prime) (u : Regular p x) (v : Regular p y) :
    residue p (x+y) = residue p x + residue p y := by
  let : Fact p.Prime := ⟨hp⟩
  have z := Regular.add hp u v
  have e := congrArg (fun t : ℤ => (t:ZMod p)) (Rat.add_num_den' x y)
  push_cast at e
  unfold residue
  field_simp [u.nonzero,v.nonzero,z.nonzero]
  linear_combination e

theorem residue_p_mul (hp : p.Prime) (u : Regular p x) :
    residue p ((p:ℚ)*x) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (((p:ℚ)*x).num:ℤ)*(x.den:ℤ) = p*x.num*((p:ℚ)*x).den := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num,←Rat.mul_den_eq_num];ring
  have e := congrArg (fun t : ℤ => (t:ZMod p)) h
  push_cast at e
  rw [ZMod.natCast_self,zero_mul,zero_mul] at e
  rw [residue,(mul_eq_zero.mp e).resolve_right u.nonzero,zero_mul]

theorem residue_inv {n : ℕ} (u : ¬ p ∣ n) :
    residue p ((n:ℚ)⁻¹) = (n:ZMod p)⁻¹ := by
  have ne : n ≠ 0 := by intro h;exact u (h.symm ▸ dvd_zero _)
  have pos : 0 < (n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ne
  simp [residue,ne,Int.sign_eq_one_of_pos pos]

theorem normalized_mass (hp : p.Prime) (u : ∀ n ∈ A, ¬ p ∣ n) :
    Regular p (mass A) ∧ residue p (mass A) = ∑ n ∈ A, (n:ZMod p)⁻¹ := by
  classical
  unfold mass
  induction A using Finset.induction_on with
  | empty => simp [Regular,residue,hp.not_dvd_one]
  | @insert n A hn ih =>
    have h := u n (mem_insert_self _ _)
    have e : Regular p ((n:ℚ)⁻¹) := by
      rw [Regular,Rat.inv_natCast_den,if_neg (by intro l; exact h (l.symm ▸ dvd_zero _))]
      exact h
    obtain ⟨r,t⟩ := ih (fun i v => u i (mem_insert_of_mem v))
    rw [sum_insert hn,sum_insert hn,residue_add hp e r,residue_inv h,t]
    exact ⟨Regular.add hp e r,rfl⟩

end
end Erdos287.Scheme18Global

