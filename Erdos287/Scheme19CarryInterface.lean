import Erdos287.Scheme19RowOwnership
import Erdos287.Scheme18HyperResolutionAndCarries
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


open Scheme17Hyper

def Critical (P : Finset ℕ) (M : ℕ) := ∀ p ∈ P, Nat.Prime p ∧ M < p^3

variable {M L p q k : ℕ} {P D U V : Finset ℕ}

theorem tier_no_square_link (u : M < p^3) (v : M < q^3) : M < p^2*q := by
  rcases le_total p q with h|h
  · rw [pow_succ] at u
    exact u.trans_le (Nat.mul_le_mul_left _ h)
  rw [pow_succ] at v
  exact v.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))

theorem tier_link_unit (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (u : M < p^3) (v : M < q^3) (sub : U ⊆ Icc (L/p+1) (M/p))
    (h : q*k ∈ U) : ¬ p ∣ q*k := by
  intro d
  have t := (hp.dvd_mul.mp d).resolve_left (fun a => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp a))
  obtain ⟨lo,hi⟩ := mem_Icc.mp (sub h)
  have dv : p^2*q ∣ q*k*p := by
    rw [sq,show p*p*q=q*p*p by ring]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left q t) p
  exact (tier_no_square_link u v).not_ge
    ((Nat.le_of_dvd (Nat.mul_pos ((Nat.succ_pos _).trans_le lo) hp.pos) dv).trans
      ((Nat.le_div_iff_mul_le hp.pos).mp hi))

theorem tier_off_eq (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (u : M < p^3) (v : M < q^3) (sub : U ⊆ Icc (L/p+1) (M/p)) (k : ℕ) :
    q*k ∈ off U p ↔ q*k ∈ U :=
  ⟨fun h => (mem_filter.mp h).1,fun h =>
    mem_filter.mpr ⟨h,tier_link_unit hp hq ne u v sub h⟩⟩

theorem tier_high_off (hq : q.Prime) (high : M.sqrt < q)
    (sub : V ⊆ Icc (L/q+1) (M/q)) : off V q = V := by
  apply filter_eq_self.mpr
  intro j hj
  obtain ⟨l,r⟩ := mem_Icc.mp (sub hj)
  exact Nat.not_dvd_of_pos_of_lt ((Nat.succ_pos _).trans_le l)
    (r.trans_lt ((Nat.div_lt_iff_lt_mul hq.pos).mpr (Nat.sqrt_lt.mp high)))

/-- The complete first-layer interface; k labels the common site pqk. -/
def linkView (p q : ℕ) (U : Finset ℕ) := cofactorSet (off U p) q

theorem tier_first_glue (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (u : M < p^3) (v : M < q^3)
    (left : U ⊆ Icc (L/p+1) (M/p)) (right : V ⊆ Icc (L/q+1) (M/q)) :
    linkView p q U = linkView q p V ↔ Shared p q U V := by
  rw [Finset.ext_iff]
  unfold Shared
  refine forall_congr' fun k => ?_
  rw [linkView,linkView,mem_cofactorSet hq.pos,mem_cofactorSet hp.pos,mul_comm k q,
    mul_comm k p,tier_off_eq hp hq ne u v left,tier_off_eq hq hp ne.symm v u right]

theorem tier_gluing_iff (band : Critical P M) (S : ℕ → Finset ℕ)
    (valid : ∀ p ∈ P, S p ⊆ Icc (L/p+1) (M/p)) :
    (∀ p ∈ P, ∀ q ∈ P, linkView p q (S p) = linkView q p (S q)) ↔
      ∃ D : Finset ℕ, ∀ p ∈ P, Projects p (S p) D := by
  rw [←glue_rows P S (fun p h => (band p h).1)]
  constructor
  · intro h p ph q qh ne
    obtain ⟨hp,u⟩ := band _ ph
    obtain ⟨hq,v⟩ := band _ qh
    exact (tier_first_glue hp hq ne u v (valid _ ph) (valid _ qh)).mp (h p ph q qh)
  intro h p ph q qh
  by_cases ne : p = q
  · subst q; rfl
  obtain ⟨hp,u⟩ := band _ ph
  obtain ⟨hq,v⟩ := band _ qh
  exact (tier_first_glue hp hq ne u v (valid _ ph) (valid _ qh)).mpr (h p ph q qh ne)

theorem three_tier_shared (inside : ∀ n ∈ D, 0 < n ∧ n ≤ M)
    (hp : p.Prime) (medium : p ≤ M.sqrt) (small : M < p^3)
    (hq : q.Prime) (high : M.sqrt < q) :
    Shared p q (firstLayer D p) (cofactorSet D q) := by
  have s := shared_of_global (A:=D) (p:=p) (q:=q)
    (U:=cofactorSet D p) (V:=cofactorSet D q)
    (fun k => by rw [mem_cofactorSet hp.pos,mul_comm])
    (fun k => by rw [mem_cofactorSet hq.pos,mul_comm])
  have sub : cofactorSet D p ⊆ Icc (0/p+1) (M/p) := by
    simpa using cofactorSet_subset inside hp.pos
  have pq := medium.trans_lt high
  intro k
  rw [firstLayer,tier_off_eq hp hq pq.ne small
    (small.trans_le (Nat.pow_le_pow_left pq.le 3)) sub,s k]

end
end Erdos287.Scheme19Row
