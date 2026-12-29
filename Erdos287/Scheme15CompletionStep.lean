import Erdos287.Scheme15Remainder

namespace Erdos287.Scheme15Completion
open Real Filter Finset Scheme14 Scheme14Digit Scheme14Completion
noncomputable section
set_option maxHeartbeats 1300000
variable {M n C B : ℕ} {F S A₀ A₁ P : Finset ℕ}

def Separated (M : ℕ) (P : Finset ℕ) : Prop :=
  ∀ h : ℤ, -(Nat.lcmUpto (cut M):ℤ) < 2*h → 2*h ≤ Nat.lcmUpto (cut M) →
    (M:ℝ)^((2:ℝ)/3) < |(h:ℝ)| →
    (M:ℝ)^((11:ℝ)/60) ≤ ∑ n ∈ P, |(h:ℝ)/n - round ((h:ℝ)/n)|^2

theorem finish (b : Base M) (sep : Separated M (pool M F))
    (rem : Remainder M C (J M \ F) (pool M F)) : Completed M (J M \ F) := by
  obtain ⟨rt,pl,ph,A₁,sub,out,kept,safe,xl,xh⟩ := rem
  obtain ⟨lo,hi,ρ,rp,ru,rare,mean,tail⟩ := rt.2 _ _ pl ph xl xh
  have m := b.1
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have sz : ((pool M F).card:ℝ) ≤ M := by
    have s : pool M F ⊆ range M := fun z hz => mem_range.mpr
      ((pool_spec M F z).mp hz).1.2.2.2.2.2
    exact Nat.cast_le.mpr ((card_le_card s).trans_eq (card_range _))
  have hl (n : ℕ) (hn : n ∈ pool M F) : (M:ℝ)/2 ≤ n := by
    have t : (M:ℝ) < 2*n := by exact_mod_cast ((pool_spec M F n).mp hn).1.2.2.2.2.1
    linarith
  let _ : NeZero (Nat.lcmUpto (cut M)) := ⟨Nat.lcmUpto_ne_zero _⟩
  obtain ⟨_,T,hT,eq⟩ := exact_completion_of_fourier_separation mp rt.1 rp ru rare sz hl
    (fun n hn => ((pool_spec M F n).mp hn).2) (by simpa only [mass,one_div] using ph)
    lo hi (excess_grid out) mean (show (0:ℝ)<1 by norm_num)
    (fun h x y z => by rw [one_mul];exact sep h x y z) tail
  have deletions : ∀ z ∈ (J M \ F) \ (A₁ \ T),
      Safe M (J M \ F) z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M) := by
    intro z hz
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hz
    by_cases f : z ∈ T
    · obtain ⟨s,d⟩ := (pool_spec M F z).mp (hT f)
      exact ⟨s,d.trans (mono_lcm (cut_le (by omega)))⟩
    exact safe z (mem_sdiff.mpr ⟨inside,fun k => outside (mem_sdiff.mpr ⟨k,f⟩)⟩)
  refine ⟨A₁ \ T,sdiff_subset.trans sub,?_,no_new (fun z hz => (deletions z hz).1),
    ⟨fun h => sub (mem_sdiff.mp h).1,?_⟩,deletions⟩
  · have h : mass T = mass A₁ - 1 := by simpa only [mass,one_div] using eq
    rw [show mass (A₁ \ T) = mass A₁ - mass T from sum_sdiff_eq_sub (hT.trans kept),
      h,sub_sub_cancel]
  · intro h
    by_contra f
    exact (lt_irrefl M) (deletions M (mem_sdiff.mpr ⟨h,f⟩)).1.2.2.2.2.2

end
end Erdos287.Scheme15Completion
