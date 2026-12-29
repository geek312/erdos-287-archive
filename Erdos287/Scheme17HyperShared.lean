import Erdos287.Scheme16ComponentExample

namespace Erdos287.Scheme17Hyper
open Finset Scheme14Cycles Scheme15Pin Scheme16Component
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000


/-- Cofactors are pulled back to the common multiples pqk. Empty
projections are allowed. -/
def Shared (p q : ℕ) (U V : Finset ℕ) : Prop :=
  ∀ k : ℕ, q*k ∈ U ↔ p*k ∈ V

def Projects (p : ℕ) (U A : Finset ℕ) : Prop :=
  ∀ j : ℕ, j ∈ U ↔ p*j ∈ A

theorem shared_of_global {p q : ℕ} {U V A : Finset ℕ}
    (u : Projects p U A) (v : Projects q V A) : Shared p q U V := by
  intro k
  rw [u,v,mul_left_comm]

private theorem pullback {p q i j : ℕ} {U V : Finset ℕ} (hp : 0 < p)
    (c : Nat.Coprime p q) (s : Shared p q U V) (jv : j ∈ V) (eq : q*j = p*i) :
    i ∈ U := by
  have dv : p ∣ q*j := ⟨i,eq⟩
  obtain ⟨k,rfl⟩ := c.dvd_of_dvd_mul_left dv
  rw [mul_left_comm] at eq
  rw [←Nat.eq_of_mul_eq_mul_left hp eq]
  exact (s k).mpr jv

theorem shared_iff_global {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (U V : Finset ℕ) :
    Shared p q U V ↔ ∃ A : Finset ℕ, Projects p U A ∧ Projects q V A := by
  have c : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun a => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp a))
  constructor
  · intro s
    refine ⟨U.image (p*·) ∪ V.image (q*·),?_,?_⟩
    · intro i
      refine ⟨fun h => mem_union_left _ (mem_image.mpr ⟨i,h,rfl⟩),?_⟩
      intro h
      rcases mem_union.mp h with a | b
      · obtain ⟨j,hj,e⟩ := mem_image.mp a
        exact Nat.eq_of_mul_eq_mul_left hp.pos e ▸ hj
      · obtain ⟨j,hj,e⟩ := mem_image.mp b
        exact pullback hp.pos c s hj e
    · intro i
      refine ⟨fun h => mem_union_right _ (mem_image.mpr ⟨i,h,rfl⟩),?_⟩
      intro h
      rcases mem_union.mp h with a | b
      · obtain ⟨j,hj,e⟩ := mem_image.mp a
        exact pullback hq.pos c.symm (fun k => (s k).symm) hj e
      · obtain ⟨j,hj,e⟩ := mem_image.mp b
        exact Nat.eq_of_mul_eq_mul_left hq.pos e ▸ hj
  · rintro ⟨A,a,b⟩
    exact shared_of_global a b

/-- Pairwise equality of the projections is also sufficient for a global
choice of sites across any finite set of prime rows. -/
theorem glue_rows (P : Finset ℕ) (a : ℕ → Finset ℕ)
    (prime : ∀ p ∈ P, Nat.Prime p) :
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Shared p q (a p) (a q)) ↔
      ∃ A : Finset ℕ, ∀ p ∈ P, Projects p (a p) A := by
  constructor
  · intro h
    refine ⟨P.biUnion (fun q => (a q).image (q*·)),?_⟩
    intro p ph i
    refine ⟨fun hi => mem_biUnion.mpr ⟨p,ph,mem_image.mpr ⟨i,hi,rfl⟩⟩,?_⟩
    intro y
    obtain ⟨q,qh,y⟩ := mem_biUnion.mp y
    obtain ⟨j,hj,e⟩ := mem_image.mp y
    by_cases t : p = q
    · subst q;exact Nat.eq_of_mul_eq_mul_left (prime p ph).pos e ▸ hj
    have c := (prime p ph).coprime_iff_not_dvd.mpr
      (fun w => t ((Nat.prime_dvd_prime_iff_eq (prime p ph) (prime q qh)).mp w))
    exact pullback (prime p ph).pos c (h p ph q qh t) hj e
  · rintro ⟨A,g⟩ p ph q qh _
    exact shared_of_global (g p ph) (g q qh)

def sharedPrune (P : Finset ℕ) (a : ℕ → Finset (Finset ℕ)) (p : ℕ) :=
  (a p).filter (fun U => ∀ q ∈ P, p ≠ q → ∃ V ∈ a q, Shared p q U V)

theorem shared_pruning (P : Finset ℕ) (a : ℕ → Finset (Finset ℕ)) (A : Finset ℕ) :
    (∀ p ∈ P, ∃ U ∈ sharedPrune P a p, Projects p U A) ↔
      (∀ p ∈ P, ∃ U ∈ a p, Projects p U A) := by
  constructor
  · intro h p ph
    obtain ⟨U,hU,u⟩ := h p ph
    exact ⟨U,(mem_filter.mp hU).1,u⟩
  intro h p ph
  obtain ⟨U,hU,u⟩ := h p ph
  refine ⟨U,mem_filter.mpr ⟨hU,?_⟩,u⟩
  intro q qh _
  obtain ⟨V,hV,v⟩ := h q qh
  exact ⟨V,hV,shared_of_global u v⟩

theorem empty_shared (p q : ℕ) : Shared p q ∅ ∅ := by simp [Shared]

end
end Erdos287.Scheme17Hyper

