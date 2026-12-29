import Erdos287.Scheme16PacketTransfer
import Erdos287.Scheme16LongSource
import Erdos287.Scheme16LongCharge

namespace Erdos287.Scheme16Dispersion
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

open Scheme16Long Scheme16Kernel

def SignedRows (β α t : ℝ) (X : ℕ) (e : ℝ) : Model := fun P pref mass =>
  ∃ (R H Q D A u l : ℕ) (Z : ℝ) (S : Finset Source) (b : TypeIBox β α t X P R H Q),
    Q ≤ D ∧ 0 < A ∧ 0 < l ∧ (∀ x ∈ S, Signed R H D x) ∧
    Generated P S (fun x => key A u l (encode D H x)) Z ∧
    pref = prefactor X b.q b.ρ b.s b.m ∧ mass = 24*Z^2*(1+log R)^8 ∧
    exponent b.q b.ξ b.ρ b.s b.m ≤ e ∧ 18*b.z ≤ t/4

theorem encoded {R H D A u l : ℕ} {P : Packet} {Z : ℝ} {S : Finset Source}
    (all : ∀ x ∈ S, Signed R H D x)
    (g : Generated P S (fun x => key A u l (encode D H x)) Z) :
    Generated P (S.image (encode D H)) (key A u l) Z := by
  classical
  obtain ⟨c,b,h⟩ := g
  let f := encode D H
  have inj : Set.InjOn f (S : Set Source) :=
    fun x hx y hy e => encode_inj (all x hx) (all y hy) e
  let coeff := fun x => if e : ∃ y ∈ S, f y = x then c e.choose else 0
  have co (y : Source) (hy : y ∈ S) : coeff (f y) = c y := by
    have e : ∃ z ∈ S, f z = f y := ⟨y,hy,rfl⟩
    unfold coeff
    rw [dif_pos e,inj e.choose_spec.1 hy e.choose_spec.2]
  refine ⟨coeff,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (congrArg norm (co y hy)).trans_le (b y hy)
  intro w hw j hj v hv
  rw [h w hw j hj v hv,sum_filter,sum_filter,sum_image inj]
  exact sum_congr rfl fun y hy => by rw [show coeff (encode D H y) = c y from co y hy]

theorem signed_pays {β α t : ℝ} {a : ℕ → ℝ} {X : ℕ} {e : ℝ} (p : Strip β α t) :
    Pays (SignedRows β α t X e) a X t e := by
  intro P pref mass valid rows
  obtain ⟨R,H,Q,D,A,u,l,Z,S,b,qd,ap,lp,all,gen,h⟩ := rows
  apply long_pays p P pref mass valid
  refine ⟨R,H,Q,D,A,u,l,Z,S.image (encode D H),b,qd,ap,lp,?_,encoded all gen,h⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact encoded_row (all y hy)

end
end Erdos287.Scheme16Dispersion
