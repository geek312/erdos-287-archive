import Erdos287.Scheme15BandDefs

/-! Two marked sites leave one of three dyadic subintervals free. -/
namespace Erdos287.Scheme15Band
open Real Finset
noncomputable section
set_option maxHeartbeats 1000000

private theorem free_interval (C : Finset ℕ) (small : C.card ≤ 2) (W : ℝ) :
    ∃ V : ℝ, (V = W ∨ V = W/2 ∨ V = W/4) ∧
      ∀ j ∈ C, ¬ (V < 2*(j:ℝ) ∧ (j:ℝ) ≤ V) := by
  by_contra! bad
  obtain ⟨i,hi,il,iu⟩ := bad W (by simp)
  obtain ⟨j,hj,jl,ju⟩ := bad (W/2) (by simp)
  obtain ⟨k,hk,kl,ku⟩ := bad (W/4) (by simp)
  have ij : i ≠ j := by rintro rfl; linarith
  have ik : i ≠ k := by rintro rfl; linarith
  have jk : j ≠ k := by rintro rfl; linarith
  have sub : ({i,j,k} : Finset ℕ) ⊆ C := by
    intro a h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact hk
  have h := (card_le_card sub).trans small
  simp [ij,ik,jk] at h

/-- The row may be required to contain P and to avoid Q. Their total
number of distinct marks is at most two. -/
theorem absorb_pins (M p : ℕ) (hp : p.Prime) (pM : M < p^2)
    (long : F₀ p ≤ (M:ℝ)/p) (cov : ∀ V : ℝ, F₀ p/4 ≤ V → V < p → Cover p V)
    (P Q : Finset ℕ) (small : (P∪Q).card ≤ 2) (disj : Disjoint P Q)
    (inside : ∀ j ∈ P, M < 8*p*j ∧ p*j ≤ M) :
    ∃ S : Finset ℕ, P ⊆ S ∧ Disjoint S Q ∧
      (∀ j ∈ S, M < 8*p*j ∧ p*j ≤ M ∧ ¬ p ∣ j) ∧
      ∑ j ∈ S, (j:ZMod p)⁻¹ = 0 := by
  let W := (M:ℝ)/p
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have wp : 0 ≤ W := by unfold W; positivity
  have wu : W < p := by
    apply (div_lt_iff₀ pp).mpr
    rw [sq] at pM
    exact_mod_cast pM
  obtain ⟨V,v,clean⟩ := free_interval _ small W
  have wt : W/4 ≤ V ∧ V ≤ W := by rcases v with e|e|e <;> constructor <;> linarith
  have vl := (div_le_div_of_nonneg_right long (by norm_num : (0:ℝ) ≤ 4)).trans wt.1
  obtain ⟨R,loc,sum⟩ := cov V vl (wt.2.trans_lt wu) (-(∑ j ∈ P, (j:ZMod p)⁻¹))
  have dr : Disjoint P R :=
    disjoint_left.mpr fun _ a b => clean _ (mem_union_left _ a) (loc _ b)
  have dq : Disjoint R Q :=
    disjoint_left.mpr fun _ a b => clean _ (mem_union_right _ b) (loc _ a)
  refine ⟨P ∪ R,subset_union_left,disjoint_union_left.mpr ⟨disj,dq⟩,?_,?_⟩
  · intro j hj
    have bounds : M < 8*p*j ∧ p*j ≤ M := by
      rcases mem_union.mp hj with a|b
      · exact inside _ a
      · obtain ⟨jl,ju⟩ := loc _ b
        have lo : W < 8*j := by linarith
        have hi := ju.trans wt.2
        have lt := (div_lt_iff₀ pp).mp lo
        have le := (le_div_iff₀ pp).mp hi
        rw [mul_right_comm] at lt
        rw [mul_comm] at le
        exact ⟨by exact_mod_cast lt,by exact_mod_cast le⟩
    refine ⟨bounds.1,bounds.2,?_⟩
    intro dvd
    have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at bounds
    have h := (Nat.mul_le_mul_left p (Nat.le_of_dvd jp dvd)).trans bounds.2
    exact pM.not_ge (by simpa [sq] using h)
  · rw [sum_union dr,sum,add_neg_cancel]

end
end Erdos287.Scheme15Band
