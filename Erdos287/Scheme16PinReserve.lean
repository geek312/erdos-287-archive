import Erdos287.Scheme16PinGrid
import Erdos287.Scheme16PinMiddle

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme16Pin
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

/-- A single collection of O(√M) even sites suffices for all compatible
initial data. Its two parts consist of binary row realizations and the
dilation of a separated grid on the scale M/d. -/
theorem reserve_safe :
    ∃ C : ℕ, ∀ᶠ M : ℕ in atTop, Reserve C M := by
  classical
  obtain ⟨C,rows⟩ := middle_supply
  refine ⟨28*budget (2*C)+1,?_⟩
  filter_upwards [scales,rows,scaled_exact,on_scales (eventually_ge_atTop 100)]
    with M haveScale ready exactGrid size
  obtain ⟨d,N,sc⟩ := haveScale
  obtain ⟨U,h⟩ := ready d N sc
  let V := middle M N U
  let W := sites d (terminal M d N)
  let R := V ∪ W
  have wc : W.card ≤ Nat.sqrt M := by
    have r : terminal M d N ⊆ range N := filter_subset _ _
    exact card_image_le.trans ((card_le_card r).trans ((card_range _).le.trans sc.cap))
  have cap : R.card ≤ (28*budget (2*C)+1)*Nat.sqrt M := by
    rw [Nat.add_mul,one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (middle_card h) wc)
  have yes (z : ℕ) (hz : z ∈ R) : Core M z := by
    rcases mem_union.mp hz with l|r
    · exact middle_core h z l
    · exact terminal_core sc (size d N sc) z r
  refine ⟨R,cap,?_,fun z hz => (yes z hz).2.2.2.2,d,N,sc.low.le,?_,sc.eq,?_⟩
  · intro z hz
    obtain ⟨a,b,c,e,_⟩ := yes z hz
    exact ⟨a,b,c,e⟩
  · exact sc.high.trans (Nat.mul_le_mul_right _ (by decide))
  intro A safe den
  obtain ⟨D,sub,dv,avoid⟩ := middle_clear sc h
    (fun z hz => safe z (mem_union_left _ hz)) den
  refine ⟨D,sub.trans subset_union_left,dv,?_⟩
  intro q dq lo hi
  obtain ⟨S,sel,eq⟩ := exactGrid d N sc q dq lo hi
  refine ⟨S,?_,eq⟩
  intro z hz
  refine mem_sdiff.mpr ⟨mem_union_right _ (sel hz),?_⟩
  intro zD
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sel hz)
  exact avoid _ zD (dvd_mul_right d j)

end
end Erdos287.Scheme16Pin

