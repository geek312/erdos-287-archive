import Erdos287.Scheme16CensusRows

/-! Non-smooth sites, compared to the disjoint union of their prime rows. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

open Scheme15Smooth
open scoped Classical

variable {a b n M : ℕ} {Y : ℝ}

theorem obstruction (y : 1≤Y) (hn : 0<n) (nm : n≤M)
    (nd : ¬ n ∣ Nat.lcmUpto ⌊Y⌋₊) (h : ¬ proper Y n) :
    ∃ p ∈ P M Y, p ∣ n := by
  by_contra! no
  apply nd
  apply lcm_of_smooth hn y _ h
  intro p pr dv
  by_contra! bad
  exact no p ((P_iff (zero_le_one.trans y)).mpr ⟨pr,bad,(Nat.le_of_dvd hn dv).trans nm⟩) dv

theorem comparison (ha : 1≤a) (y : 1≤Y) :
    ((rows M a M 1 Y).card:ℝ) ≤ (Bad M a Y).card ∧
    ((Bad M a Y).card:ℝ) ≤ (rows M a M 1 Y).card + 8*(M:ℝ)/√Y := by
  constructor
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨p,hp,j⟩ := mem_biUnion.mp hn
    obtain ⟨pr,large,_⟩ := (P_iff (zero_le_one.trans y)).mp hp
    obtain ⟨q,dv⟩ := mem_filter.mp j
    rw [one_mul] at dv
    refine mem_filter.mpr ⟨q,?_⟩
    intro k
    exact Scheme14Digit.higher_power (b:=0) pr
      (by simpa using (Nat.floor_lt (zero_le_one.trans y)).mpr large)
      (by simpa using dv.trans k)
  · have sub : Bad M a Y ⊆ rows M a M 1 Y ∪ (Ioc 0 M).filter (proper Y) := by
      intro n hn
      obtain ⟨h,nd⟩ := mem_filter.mp hn
      obtain ⟨u,v⟩ := mem_Icc.mp h
      by_cases r : proper Y n
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.trans u,v⟩,r⟩)
      obtain ⟨p,hp,dv⟩ := obstruction y (ha.trans u) v nd r
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨h,by simpa using dv⟩⟩)
    have t := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at t
    exact t.trans (add_le_add le_rfl (proper_count y M))

theorem even_comparison (ha : 1≤a) (bm : b≤M) (y : 2≤Y) :
    ((multiples a b 2).card:ℝ) ≤
      ((Icc a b).filter (fun n => Even n ∧ n ∣ Nat.lcmUpto ⌊Y⌋₊)).card +
      ((rows M a b 2 Y).card + 8*(M:ℝ)/√Y) := by
  let good := (Icc a b).filter (fun n => Even n ∧ n ∣ Nat.lcmUpto ⌊Y⌋₊)
  have sub : multiples a b 2 ⊆ good ∪ (rows M a b 2 Y ∪ (Ioc 0 M).filter (proper Y)) := by
    intro n hn
    obtain ⟨h,dn⟩ := mem_filter.mp hn
    obtain ⟨u,v⟩ := mem_Icc.mp h
    by_cases nd : n ∣ Nat.lcmUpto ⌊Y⌋₊
    · exact mem_union_left _ (mem_filter.mpr ⟨h,even_iff_two_dvd.mpr dn,nd⟩)
    refine mem_union_right _ ?_
    by_cases r : proper Y n
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.trans u,v.trans bm⟩,r⟩)
    obtain ⟨p,hp,dv⟩ := obstruction (by linarith : 1≤Y) (ha.trans u) (v.trans bm) nd r
    obtain ⟨pr,lt,_⟩ := (P_iff (by linarith : 0≤Y)).mp hp
    have lt' : 2<p := by exact_mod_cast y.trans_lt lt
    have c := (Nat.coprime_primes Nat.prime_two pr).mpr lt'.ne
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨p,hp,mem_filter.mpr ⟨h,c.mul_dvd_of_dvd_of_dvd dn dv⟩⟩)
  have t := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)))
  rw [Nat.cast_add,Nat.cast_add] at t
  exact t.trans (add_le_add le_rfl (add_le_add le_rfl (proper_count (by linarith) M)))

end
end Erdos287.Scheme16Census
