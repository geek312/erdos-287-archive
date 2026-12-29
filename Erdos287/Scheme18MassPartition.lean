import Erdos287.Scheme17HypergraphAndCoupling

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

def reciprocalMass (S : Finset ℕ) : ℝ := ∑ i ∈ S, 1 / (i:ℝ)

def cost (L M q : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ j ∈ Icc (L/q+1) (M/q) \ S, 1 / ((j*q:ℕ):ℝ)

def missing (L M : ℕ) (A : Finset ℕ) (q : ℕ) :=
  ((Icc (L/q+1) (M/q)) \ cofactorSet A q).image (· * q)

def lowSites (L M : ℕ) (A Q : Finset ℕ) :=
  (Ioc L M \ A) \ Q.biUnion (missing L M A)

def HighPrimes (Q : Finset ℕ) (M : ℕ) : Prop :=
  ∀ q ∈ Q, Nat.Prime q ∧ Nat.sqrt M < q

variable {L M q : ℕ} {S A Q : Finset ℕ}

theorem missing_iff {x : ℕ} (qp : 0 < q) :
    x ∈ missing L M A q ↔ x ∈ Ioc L M \ A ∧ q ∣ x := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨t,u⟩ := mem_sdiff.mp hj
    obtain ⟨l,r⟩ := mem_Icc.mp t
    exact ⟨mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul qp).mp l,
      (Nat.le_div_iff_mul_le qp).mp r⟩,mt (mem_cofactorSet qp).mpr u⟩,Nat.dvd_mul_left _ _⟩
  rintro ⟨h,dv⟩
  obtain ⟨l,r⟩ := mem_Ioc.mp (mem_sdiff.mp h).1
  refine mem_image.mpr ⟨x/q,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right r⟩,?_⟩,Nat.div_mul_cancel dv⟩
  · exact (Nat.div_lt_iff_lt_mul qp).mpr (by rwa [Nat.div_mul_cancel dv])
  rw [mem_cofactorSet qp,Nat.div_mul_cancel dv]
  exact (mem_sdiff.mp h).2

theorem high_disjoint (h : HighPrimes Q M) :
    (Q : Set ℕ).PairwiseDisjoint (missing L M A) := by
  intro p hp q hq ne
  obtain ⟨pp,lp⟩ := h p hp
  obtain ⟨pq,lq⟩ := h q hq
  have co := pp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq pp pq).mp d))
  apply disjoint_left.mpr
  intro x xp xq
  obtain ⟨u,d⟩ := (missing_iff pp.pos).mp xp
  obtain ⟨l,r⟩ := mem_Ioc.mp (mem_sdiff.mp u).1
  have dv := co.mul_dvd_of_dvd_of_dvd d ((missing_iff pq.pos).mp xq).2
  exact ((Nat.lt_succ_sqrt M).trans_le (Nat.mul_le_mul lp lq)).not_ge
    ((Nat.le_of_dvd (by omega) dv).trans r)

theorem cost_nonneg (L M q : ℕ) (S : Finset ℕ) : 0 ≤ cost L M q S :=
  sum_nonneg fun _ _ => by positivity

theorem mass_split (h : HighPrimes Q M) (inside : A ⊆ Ioc L M) :
    (∑ q ∈ Q, cost L M q (cofactorSet A q)) +
      reciprocalMass (lowSites L M A Q) = reciprocalMass (Ioc L M) - reciprocalMass A := by
  have sub : Q.biUnion (missing L M A) ⊆ Ioc L M \ A := by
    intro x hx
    obtain ⟨p,hp,v⟩ := mem_biUnion.mp hx
    exact ((missing_iff (h p hp).1.pos).mp v).1
  have s : reciprocalMass (Q.biUnion (missing L M A)) =
      ∑ q ∈ Q, cost L M q (cofactorSet A q) := by
    rw [reciprocalMass,sum_biUnion (high_disjoint h)]
    refine sum_congr rfl fun p hp => ?_
    rw [missing,sum_image]
    · rfl
    · intro i _ j _ e
      exact Nat.mul_right_cancel (h p hp).1.pos e
  rw [←s,reciprocalMass,reciprocalMass,lowSites,sum_sdiff_eq_sub sub,
    sum_sdiff_eq_sub inside,add_sub_cancel]
  rfl

theorem mass_split_exceptional (h : HighPrimes Q M) (ok : IsExceptionalSet A)
    (hm : A.max' ok.nonempty = M) (hl : L < A.min' ok.nonempty) :
    (∑ q ∈ Q, cost L M q (cofactorSet A q)) =
      reciprocalMass (Ioc L M) - 1 - reciprocalMass (lowSites L M A Q) := by
  have inc : A ⊆ Ioc L M := fun _ hA => mem_Ioc.mpr
    ⟨hl.trans_le (A.min'_le _ hA),(A.le_max' _ hA).trans_eq hm⟩
  have one : reciprocalMass A = 1 := by
    have e := congrArg (fun x : ℚ => (x:ℝ)) ok.sum_inv_eq_one
    simpa [reciprocalMass] using e
  rw [←one]
  exact eq_sub_iff_add_eq.mpr (mass_split h inc)

end
end Erdos287.Scheme18Global

