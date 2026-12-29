import Erdos287.Scheme13UnitSets

/-! Z counts two consecutive missing denominators inside the span.
A single common list covers every obstruction to counting the pairs
of multiples of large primes among these missing pairs. -/
namespace Erdos287.Scheme13PairObstruction
open Finset Real Scheme13UnitSets Scheme9Paths
open private excluded from Erdos287.Scheme12LongBands
open scoped Classical
noncomputable section

def largeFactor (M : ℕ) (u : ℝ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (M:ℝ) < u*p

def forcedPairs (M : ℕ) (u : ℝ) : Finset ℕ :=
  (range M).filter (fun m => exp (-1)*M + 1 ≤ (m:ℝ) ∧
    largeFactor M u m ∧ largeFactor M u (m+1))

def missing (A : Finset ℕ) (h : A.Nonempty) :=
  (Ico (A.min' h) (A.max' h)).filter (fun m => m ∉ A ∧ m+1 ∉ A)

def charge (M T : ℕ) :=
  excluded M T ∪ (excluded M T).image (fun n => n-1)

variable {M T n : ℕ} {A : Finset ℕ} {u : ℝ}

theorem no_gaps (h : Representation A) : IsExceptionalSet A ↔ missing A h.nonempty = ∅ := by
  constructor
  · intro ha
    refine eq_empty_iff_forall_notMem.mpr fun m e => ?_
    obtain ⟨hi,hm,hn⟩ := mem_filter.mp e
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    exact (ha.gap_le_two m lo up).elim hm hn
  · intro he
    refine ⟨h.nonempty,h.two_le,h.sum_inv_eq_one,?_⟩
    intro m lo up
    by_contra! bad
    have mem : m ∈ missing A h.nonempty := mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,up⟩,bad⟩
    rw [he] at mem
    exact notMem_empty m mem

theorem charge_bound (M T : ℕ) :
    (charge M T).card ≤ 2*(entropyList M (3*T)).card*(3*T) := by
  let E := excluded M T
  have hs : E.card ≤ (entropyList M (3*T)).card*(3*T) := by
    unfold E excluded
    exact card_image_le.trans (by rw [card_product,Nat.card_Icc]; simp)
  have h : (charge M T).card ≤ E.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [mul_assoc,two_mul]
  exact h.trans (Nat.add_le_add hs hs)

theorem large_present (h : Representation A) (hm : A.max' h.nonempty = M)
    (hu : u ≤ (3:ℝ)*T) (ht : (3*T)^2 < M) (tp : 0 < T)
    (hn : n ∈ A) (hp : largeFactor M u n) : n ∈ excluded M T := by
  obtain ⟨p,pr,d,lt⟩ := hp
  have e := lt.trans_le (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p))
  exact excluded_hit h hm ht tp hn pr d (by exact_mod_cast e)

theorem pair_subset (h : Representation A) (hm : A.max' h.nonempty = M)
    (hu : u ≤ (3:ℝ)*T) (ht : (3*T)^2 < M) (tp : 0 < T) :
    forcedPairs M u ⊆ missing A h.nonempty ∪ charge M T := by
  intro n hn
  obtain ⟨e,lo,p,q⟩ := mem_filter.mp hn
  by_cases he : n ∈ A
  · exact mem_union_right _ (mem_union_left _ (large_present h hm hu ht tp he p))
  by_cases hf : n+1 ∈ A
  · have eq : n+1-1 = n := by omega
    exact mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨n+1,large_present h hm hu ht tp hf q,eq⟩))
  have a : (A.min' h.nonempty:ℝ) ≤ n := by linarith only [h.start hm,lo]
  exact mem_union_left _ (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨by exact_mod_cast a,(mem_range.mp e).trans_eq hm.symm⟩,he,hf⟩)

theorem finite (h : Representation A) (hm : A.max' h.nonempty = M)
    (hu : u ≤ (3:ℝ)*T) (ht : (3*T)^2 < M) (tp : 0 < T) :
    (forcedPairs M u).card ≤ (missing A h.nonempty).card +
      2*(entropyList M (3*T)).card*(3*T) :=
  (card_le_card (pair_subset h hm hu ht tp)).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl (charge_bound M T)))

theorem exceptional_subset (h : IsExceptionalSet A) (hm : A.max' h.nonempty = M)
    (hu : u ≤ (3:ℝ)*T) (ht : (3*T)^2 < M) (tp : 0 < T) :
    forcedPairs M u ⊆ charge M T := by
  have he := pair_subset (of_exceptional h) hm hu ht tp
  rwa [(no_gaps (of_exceptional h)).mp h,empty_union] at he

end
end Erdos287.Scheme13PairObstruction
