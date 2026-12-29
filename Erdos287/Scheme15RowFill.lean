import Erdos287.Scheme15RowGrowth

/-! Reach a prescribed residue by choosing distinct indices. The shift
argument uses unrestricted sums only to locate one useful unused term. -/
namespace Erdos287.Scheme15Row
open Finset
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1200000

variable {p m : ℕ} [Fact p.Prime]

private theorem deficit {R A : Finset (ZMod p)} {x : ZMod p} (h : x ∉ R + A) :
    A.card ≤ p-R.card := by
  have sub : A.image (fun a => x-a) ⊆ Rᶜ := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_compl.mpr fun hh => h (mem_add.mpr ⟨x-a,hh,a,ha,sub_add_cancel _ _⟩)
  have inj : Function.Injective (fun a => x-a) := fun _ _ e => sub_right_injective e
  have size := card_le_card sub
  rw [card_image_of_injective _ inj,card_compl,ZMod.card] at size
  exact size

theorem fill (f : ℕ → ZMod p) (x : ZMod p) (k : ℕ)
    (R : Finset (ZMod p)) (W : Finset ℕ) (mn : 0 < m)
    (nonzero : ∀ j ∈ W, f j ≠ 0)
    (many : ∀ T ⊆ W, W.card ≤ T.card + k → p ≤ m*(T.image f).card)
    (start : p ≤ m*R.card) (fuel : m^3*p ≤ m^3*R.card+k*p) :
    ∃ z ∈ R, ∃ T ⊆ W, T.card ≤ k ∧ z + ∑ j ∈ T, f j = x := by
  induction k generalizing R W with
  | zero =>
    have full : R = univ := by
      apply eq_univ_of_card _ ((card_le_univ _).antisymm _)
      rw [ZMod.card]
      rw [zero_mul,add_zero] at fuel
      exact Nat.le_of_mul_le_mul_left fuel (pow_pos mn _)
    exact ⟨x,by rw [full];exact mem_univ _,∅,empty_subset _,le_rfl,by simp⟩
  | succ k ih =>
    by_cases h : x ∈ R + W.image f
    · obtain ⟨z,hz,a,ha,e⟩ := mem_add.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact ⟨z,hz,{j},singleton_subset_iff.mpr hj,by simp,by simpa using e⟩
    have hd := many W (Subset.refl _) (Nat.le_add_right _ _)
    have nz : (0:ZMod p) ∉ W.image f := by
      intro u
      obtain ⟨j,hj,e⟩ := mem_image.mp u
      exact nonzero j hj e
    obtain ⟨a,ha,ga⟩ := gain_exists hd nz start
      (hd.trans (Nat.mul_le_mul_left _ (deficit h)))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have sm : ∀ T ⊆ W.erase j, (W.erase j).card ≤ T.card + k → p ≤ m*(T.image f).card := by
      intro T sub ht
      apply many T (sub.trans (erase_subset _ _))
      rw [card_erase_of_mem hj] at ht
      omega
    have fuel' : m^3*p ≤ m^3*(shift R (f j) ∪ R).card+k*p := by
      rw [shift_gain,Nat.mul_add]
      rw [Nat.succ_mul] at fuel
      omega
    have big := start.trans (Nat.mul_le_mul_left _
      (card_le_card (subset_union_right (s₁:=shift R (f j)) (s₂:=R))))
    obtain ⟨z,hz,T,sub,sz,e⟩ := ih (shift R (f j) ∪ R) (W.erase j)
      (fun t ht => nonzero t (mem_of_mem_erase ht)) sm big fuel'
    rcases mem_union.mp hz with hs|hr
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
      have notin : j ∉ T := fun ht => (mem_erase.mp (sub ht)).1 rfl
      refine ⟨b,hb,insert j T,insert_subset hj (sub.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem notin]
        omega
      · rw [sum_insert notin,← add_assoc,e]
    · exact ⟨z,hr,T,sub.trans (erase_subset _ _),sz.trans (Nat.le_succ _),e⟩

end
end Erdos287.Scheme15Row
