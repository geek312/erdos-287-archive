import Erdos287.Scheme19CoCapacity
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


/-- Charge each omitted denominator to its largest selected prime divisor;
a denominator with none stays in the residual set. -/
def owner (P : Finset ℕ) (n : ℕ) := (P.filter (· ∣ n)).sup id

def ownedMissing (L M : ℕ) (D P : Finset ℕ) (p : ℕ) :=
  (missing L M D p).filter (fun n => owner P n = p)

def ownCost (L M : ℕ) (P : Finset ℕ) (p : ℕ) (U : Finset ℕ) :=
  ∑ j ∈ (Icc (L/p+1) (M/p) \ U).filter (fun j => owner P (j*p) = p), 1 / ((j*p:ℕ):ℝ)

variable {L M p q n : ℕ} {P D : Finset ℕ}

theorem owner_selected (h : p ∈ P) (d : p ∣ n) :
    owner P n ∈ P ∧ owner P n ∣ n ∧ p ≤ owner P n := by
  have b : p ∈ P.filter (· ∣ n) := mem_filter.mpr ⟨h,d⟩
  have l := le_sup (f:=id) b
  have m : owner P n ∈ P.filter (· ∣ n) := by
    obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' ⟨p,b⟩ id
    rw [owner,←sup'_eq_sup ⟨p,b⟩,e]
    exact hi
  exact ⟨(mem_filter.mp m).1,(mem_filter.mp m).2,l⟩

theorem owner_high (prime : ∀ i ∈ P, Nat.Prime i) (hq : q ∈ P) (high : M.sqrt < q)
    (pos : 0 < n) (hi : n ≤ M) (d : q ∣ n) : owner P n = q := by
  obtain ⟨t,u,v⟩ := owner_selected hq d
  exact large_prime_divisor_unique pos hi (prime _ t) (prime _ hq)
    (by rw [sq];exact Nat.sqrt_lt.mp (high.trans_le v))
    (by rw [sq];exact Nat.sqrt_lt.mp high) u d

theorem owned_cost_high (prime : ∀ i ∈ P, Nat.Prime i) (hq : q ∈ P) (high : M.sqrt < q)
    (L : ℕ) (U : Finset ℕ) : ownCost L M P q U = cost L M q U := by
  unfold ownCost cost
  rw [filter_eq_self.mpr]
  intro j hj
  obtain ⟨l,r⟩ := mem_Icc.mp (mem_sdiff.mp hj).1
  have pos := (prime _ hq).pos
  exact owner_high prime hq high (Nat.mul_pos ((Nat.succ_pos _).trans_le l) pos)
    ((Nat.le_div_iff_mul_le pos).mp r) (Nat.dvd_mul_left q j)

theorem own_charge_site (hp : 0 < p) (D P : Finset ℕ) (L M : ℕ) :
    reciprocalMass (ownedMissing L M D P p) = ownCost L M P p (cofactorSet D p) := by
  rw [reciprocalMass,ownedMissing,missing,filter_image,sum_image]
  · rfl
  intro i _ j _ h
  exact Nat.mul_right_cancel hp h

theorem own_disjoint (L M : ℕ) (D P : Finset ℕ) :
    (P : Set ℕ).PairwiseDisjoint (ownedMissing L M D P) := by
  intro p _ q _ ne
  exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem owner_coverage (pos : ∀ i ∈ P, 0 < i) (L M : ℕ) (D : Finset ℕ) :
    P.biUnion (ownedMissing L M D P) = P.biUnion (missing L M D) := by
  ext n
  constructor
  · intro h
    obtain ⟨p,hp,e⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨p,hp,(mem_filter.mp e).1⟩
  intro h
  obtain ⟨p,hp,e⟩ := mem_biUnion.mp h
  obtain ⟨u,d⟩ := (missing_iff (pos _ hp)).mp e
  obtain ⟨a,b,_⟩ := owner_selected hp d
  exact mem_biUnion.mpr ⟨_,a,mem_filter.mpr ⟨(missing_iff (pos _ a)).mpr ⟨u,b⟩,rfl⟩⟩

theorem own_mass_partition (pos : ∀ i ∈ P, 0 < i) (inside : D ⊆ Ioc L M) :
    (∑ p ∈ P, ownCost L M P p (cofactorSet D p)) + reciprocalMass (lowSites L M D P) =
      reciprocalMass (Ioc L M) - reciprocalMass D := by
  have sub : P.biUnion (missing L M D) ⊆ Ioc L M \ D := by
    intro n hn
    obtain ⟨p,hp,e⟩ := mem_biUnion.mp hn
    exact ((missing_iff (pos _ hp)).mp e).1
  have t : reciprocalMass (P.biUnion (missing L M D)) =
      ∑ p ∈ P, ownCost L M P p (cofactorSet D p) := by
    rw [←owner_coverage pos,reciprocalMass,sum_biUnion (own_disjoint _ _ _ _)]
    exact sum_congr rfl (fun p hp => own_charge_site (pos p hp) D P L M)
  rw [←t,reciprocalMass,reciprocalMass,lowSites,sum_sdiff_eq_sub sub,
    sum_sdiff_eq_sub inside,add_sub_cancel]
  rfl

theorem own_mass_unit (pos : ∀ i ∈ P, 0 < i) (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty) :
    (∑ p ∈ P, ownCost L M P p (cofactorSet D p)) =
      reciprocalMass (Ioc L M) - 1 - reciprocalMass (lowSites L M D P) := by
  have inc : D ⊆ Ioc L M := fun _ hD => mem_Ioc.mpr
    ⟨hl.trans_le (D.min'_le _ hD),(D.le_max' _ hD).trans_eq hm⟩
  have one : reciprocalMass D = 1 := by
    have e := congrArg (fun x : ℚ => (x:ℝ)) ok.sum_inv_eq_one
    simpa [reciprocalMass] using e
  rw [←one]
  exact eq_sub_iff_add_eq.mpr (own_mass_partition pos inc)

end
end Erdos287.Scheme19Row
