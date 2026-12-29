import Erdos287.Scheme16MITMWindow

/-! A sorted half-row test with any finite set of required cofactors. -/
namespace Erdos287.Scheme17MITM
open Finset Scheme4 Scheme15A3 Scheme16MITM
set_option maxHeartbeats 500000
set_option maxRecDepth 64000

/-- Remove the pinned sites before splitting the free row in half. -/
def available (l b : ℕ) (pins : Finset ℕ) :=
  (List.range' l (b+1-l)).filter (fun k => decide (k ∉ pins))

def test (p z U : ℕ) (pins : Finset ℕ) : Bool :=
  let b := U/p
  let D := lcmUpTo b
  let ks := available (z/p+1) b pins
  let h := ks.length/2
  passes (sums true p D (total D pins) (ks.take h)) (sums false p D 0 (ks.drop h))

abbrev Pattern (p z U : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc (z/p+1) (U/p) ∧ p ∣ cofactorNumerator (U/p) S

abbrev Missing (p z U : ℕ) (pins : Finset ℕ) (i : ℕ) (S : Finset ℕ) : Prop :=
  Pattern p z U S ∧ pins.erase i ⊆ S ∧ i ∉ S

/-- Each proper subset of the pins has a realization in the upper-endpoint
cofactor row. No realization contains all the pins. -/
def Minimal (p z U : ℕ) (pins : Finset ℕ) : Prop :=
  (∀ S, Pattern p z U S → ¬ pins ⊆ S) ∧
  ∀ T : Finset ℕ, T ⊂ pins → ∃ S, Pattern p z U S ∧ T ⊆ S

variable {p z U : ℕ} {pins S : Finset ℕ}

theorem pins_sound (hp : 0 < p) (ok : test p z U pins = true)
    (valid : Pattern p z U S) (inc : pins ⊆ S) : False := by
  let l := z/p+1
  let b := U/p
  let D := lcmUpTo b
  let ks := available l b pins
  let xs := ks.take (ks.length/2)
  let ys := ks.drop (ks.length/2)
  let F := S \ pins
  have cover (k : ℕ) (hk : k ∈ F) : k ∈ xs ∨ k ∈ ys := by
    obtain ⟨e,unpinned⟩ := mem_sdiff.mp hk
    obtain ⟨low,high⟩ := mem_Icc.mp (valid.1 e)
    apply List.mem_append.mp
    rw [show xs++ys=ks from List.take_append_drop ..]
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨k-l,by omega,by omega⟩,
      decide_eq_true unpinned⟩
  let T := F.filter fun k => k ∈ xs
  let V := F \ T
  have lt (k : ℕ) (hk : k ∈ T) : k ∈ xs := (mem_filter.mp hk).2
  have rt (k : ℕ) (hk : k ∈ V) : k ∈ ys := by
    obtain ⟨f,e⟩ := mem_sdiff.mp hk
    exact (cover k f).resolve_left (fun t => e (mem_filter.mpr ⟨f,t⟩))
  have norm : cofactorNumerator b S = total D pins + total D T + total D V := by
    change total D S = _
    have x : total D F + total D pins = total D S := sum_sdiff inc
    have y : total D V + total D T = total D F := sum_sdiff (filter_subset _ _)
    omega
  have dvd : p ∣ cofactorNumerator b S := valid.2
  rw [norm] at dvd
  exact collision hp lt rt dvd ok

theorem minimal_of_missing (hp : 0 < p) (ok : test p z U pins = true)
    (positive : ∀ i ∈ pins, ∃ S, Missing p z U pins i S) : Minimal p z U pins := by
  refine ⟨fun _ v h => pins_sound hp ok v h,?_⟩
  intro T ht
  obtain ⟨i,hi,miss⟩ := exists_of_ssubset ht
  obtain ⟨S,valid,has,_⟩ := positive i hi
  exact ⟨S,valid,fun j hj => has (mem_erase.mpr ⟨by rintro rfl; exact miss hj,ht.1 hj⟩)⟩

theorem row_pattern {A : Finset ℕ} (h : IsExceptionalSet A) (hi : A.max' h.nonempty ≤ U)
    (first : z < A.min' h.nonempty) (hp : p.Prime) : Pattern p z U (cofactorSet A p) := by
  have sub : cofactorSet A p ⊆ Icc (z/p+1) (U/p) := by
    intro k hk
    have v := (mem_cofactorSet hp.pos).mp hk
    exact mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr (first.trans_le (A.min'_le _ v)),
      (Nat.le_div_iff_mul_le hp.pos).mpr ((A.le_max' _ v).trans hi)⟩
  exact ⟨sub,prime_dvd_cofactorNumerator (fun n hn => lt_of_lt_of_le
    (by decide) (h.two_le n hn)) h.sum_inv_eq_one hp
    (sub.trans (Icc_subset_Icc_left (Nat.succ_pos _)))⟩

end Erdos287.Scheme17MITM
