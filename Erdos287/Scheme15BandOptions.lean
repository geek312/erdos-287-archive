import Erdos287.Scheme15BandPins
import Erdos287.Scheme15BandThreshold
import Erdos287.Scheme15PinEntropy
import Erdos287.Scheme13Subpower

/-! Conversion of the modular coverage into arithmetic cofactor options
with the lower endpoint of Note IV. An internal conflict requires separate
realizability and joint incompatibility in exactly the same row family. -/
namespace Erdos287.Scheme15Band
open Filter Real Finset Scheme15Pin Scheme4 Scheme9Paths
open private reduced_dvd from Erdos287.Scheme9PropagationPaths
noncomputable section
set_option maxHeartbeats 1500000

variable {M p i j : ℕ} {S : Finset ℕ}

theorem pin_solutions :
    ∀ᶠ M : ℕ in atTop, ∀ p : ℕ, p.Prime → M<p^2 → F₀ p ≤ (M:ℝ)/p →
    ∀ P Q : Finset ℕ, (P∪Q).card ≤ 2 → Disjoint P Q →
      (∀ j ∈ P, M < 8*p*j ∧ p*j ≤ M) →
      ∃ S : Finset ℕ, P ⊆ S ∧ Disjoint S Q ∧
        (∀ j ∈ S, M < 8*p*j ∧ p*j ≤ M ∧ ¬p ∣ j) ∧ ∑ j ∈ S, (j:ZMod p)⁻¹ = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp coverage
  filter_upwards [eventually_ge_atTop (N^2)] with M big p hp mp long
  have np : N ≤ p := by
    by_contra! h
    exact mp.not_ge ((Nat.pow_le_pow_left h.le 2).trans big)
  exact absorb_pins M p hp mp long (hN p np hp)

theorem site_iff (hp : p.Prime) :
    j ∈ Icc (M/8/p+1) (M/p) ↔ M < 8*p*j ∧ p*j ≤ M := by
  rw [mem_Icc,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hp.pos,
    Nat.div_lt_iff_lt_mul (by decide : 0<8),Nat.le_div_iff_mul_le hp.pos]
  rw [mul_comm j p,mul_comm (p*j),←mul_assoc]

theorem option_of_sum (hp : p.Prime)
    (ok : ∀ j ∈ S, M < 8*p*j ∧ p*j ≤ M ∧ ¬p ∣ j)
    (zero : ∑ j ∈ S, (j:ZMod p)⁻¹ = 0) : S ∈ arithOptions (M/8) M p := by
  have : Fact p.Prime := ⟨hp⟩
  have sub : S ⊆ Icc (M/8/p+1) (M/p) := fun j hj =>
    (site_iff hp).mpr ⟨(ok j hj).1,(ok j hj).2.1⟩
  refine arith_mem.mpr ⟨sub,?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  calc
    _ = (lcmUpTo (M/p) : ZMod p) * ∑ j ∈ S, (j:ZMod p)⁻¹ := by
      rw [cofactorNumerator,Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro j hj
      have a := mem_Icc.mp (sub hj)
      have dv := (dvd_lcmUpTo ((Nat.succ_pos _).trans_le a.1) a.2).1
      have nz : (j:ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff];exact (ok _ hj).2.2
      rw [← div_eq_mul_inv,eq_div_iff nz,← Nat.cast_mul,Nat.div_mul_cancel dv]
    _ = _ := by rw [zero,mul_zero]

def Conflict (M p i j : ℕ) : Prop :=
  (∃ S ∈ arithOptions (M/8) M p, i ∈ S) ∧
  (∃ S ∈ arithOptions (M/8) M p, j ∈ S) ∧
  ¬ ∃ S ∈ arithOptions (M/8) M p, i ∈ S ∧ j ∈ S

theorem conflict_short :
    ∀ᶠ M : ℕ in atTop, ∀ p i j : ℕ, p.Prime → M<p^2 →
      Conflict M p i j → (M:ℝ)/p < F₀ p := by
  filter_upwards [pin_solutions] with M pins p i j hp mp bad
  obtain ⟨⟨A,aa,ai⟩,⟨B,bb,bj⟩,notboth⟩ := bad
  by_contra! long
  have inside (n) (h : n ∈ ({i,j} : Finset ℕ)) : M < 8*p*n ∧ p*n ≤ M := by
    apply (site_iff hp).mp
    rcases mem_insert.mp h with rfl|e
    · exact (arith_mem.mp aa).1 ai
    rw [mem_singleton.mp e]
    exact (arith_mem.mp bb).1 bj
  obtain ⟨S,inc,_,h,e⟩ := pins p hp mp long {i,j} ∅
    (by rw [union_empty];exact (card_insert_le _ _).trans (by simp)) (by simp) inside
  exact notboth ⟨S,option_of_sum hp h e,inc (by simp),inc (by simp)⟩

theorem conflict_list {t : ℕ} (hp : p.Prime) (mp : M<p^2)
    (ht : 0<t) (short : M/t<p) (bad : Conflict M p i j) : p ∈ entropyList M t := by
  obtain ⟨S,s,h⟩ := bad.1
  obtain ⟨sub,dv⟩ := arith_mem.mp s
  have ss : S ⊆ Icc 1 (M/p) := sub.trans (Icc_subset_Icc (Nat.succ_pos _) le_rfl)
  have sm : M/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using mp)
  have bound := (Nat.div_lt_iff_lt_mul ht).mp short
  have hi : M/p<t := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [mul_comm])
  have ne : S.Nonempty := ⟨i,h⟩
  exact mem_biUnion.mpr ⟨S,mem_erase.mpr ⟨ne.ne_empty,
    mem_powerset.mpr (ss.trans (Icc_subset_Icc le_rfl hi.le))⟩,
    mem_filter.mpr ⟨reduced_dvd hp sm ss ne dv,short⟩⟩

end
end Erdos287.Scheme15Band
