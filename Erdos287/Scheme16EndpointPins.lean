import Erdos287.Scheme16EndpointFeasible
import Erdos287.Scheme16GreedyDefs

/-! Only neighbors above the high-row threshold need to be fixed. Once reserved they allow all subsequent safe choices independently of the lower endpoint. -/
namespace Erdos287.Scheme16Extension
open Filter Finset Real Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1200000

def neighbors (R : Finset ℕ) := R.image (fun z => z-1) ∪ R.image (fun z => z+1)
def pins (M : ℕ) (R : Finset ℕ) := (neighbors R).filter fun z => ¬ z ∣ Nat.lcmUpto (Nat.sqrt M)

variable {M a : ℕ} {F R : Finset ℕ}

theorem neighbors_spec (z : ℕ) (hz : z ∈ neighbors R) :
    ∃ u ∈ R, z = u-1 ∨ z = u+1 := by
  rcases mem_union.mp hz with l|r
  · obtain ⟨u,h,rfl⟩ := mem_image.mp l
    exact ⟨u,h,Or.inl rfl⟩
  obtain ⟨u,h,rfl⟩ := mem_image.mp r
  exact ⟨u,h,Or.inr rfl⟩

theorem pins_bound : (pins M R).card ≤ 2*R.card := by
  rw [two_mul]
  exact (card_filter_le _ _).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem pins_safe
    (rs : ∀ z ∈ R, M+4 ≤ 2*z ∧ z<M ∧ z ∣ Nat.lcmUpto (Nat.sqrt M) ∧ Even z)
    (am : a ≤ M/2) (sf : F ⊆ high M a) (dj : Disjoint F (pins M R)) :
    ∀ z ∈ R, Safe M (Icc a M \ F) z := by
  have free : ∀ z ∈ neighbors R, z∉F := by
    intro z hz hf
    exact disjoint_left.mp dj hf (mem_filter.mpr ⟨hz,(mem_filter.mp (sf hf)).2⟩)
  intro z hz
  obtain ⟨l,u,d,e⟩ := rs z hz
  exact ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,u.le⟩,fun t => (mem_filter.mp (sf t)).2 d⟩,
    mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),free _ (mem_union_left _
      (mem_image.mpr ⟨z,hz,rfl⟩))⟩,
    mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),free _ (mem_union_right _
      (mem_image.mpr ⟨z,hz,rfl⟩))⟩,e,by omega,u⟩

theorem extension_from_complete (C : ℝ) (hC : 1 ≤ C) (proof : Scheme16Greedy.Complete C) :
    ∃ K : ℕ, ∀ᶠ M : ℕ in atTop, ∃ P : Finset ℕ, P.card ≤ K*Nat.sqrt M ∧
    P ⊆ high M (M/2+1) ∧ (∀ z ∈ P, ¬ Scheme15Neighbor.huge M z) ∧
    ∀ a : ℕ, 332/1000*(M:ℝ) ≤ a →
      (a:ℝ) ≤ (exp (-1) - (10*C+10)*log (log M)/log M)*M →
    ∀ F : Finset ℕ, Disjoint F P → (F.card:ℝ) ≤ C*log (log M)/log M*M →
      (Feasible M a F ↔ Realized M a F) := by
  obtain ⟨K,h⟩ := proof
  refine ⟨2*K,?_⟩
  filter_upwards [h,Scheme16Endpoints.room C hC] with M data massroom
  obtain ⟨r,sz,sites,good,complete⟩ := data
  refine ⟨pins M r,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    exact pins_bound.trans (Nat.mul_le_mul_left _ sz)
  · intro z hz
    obtain ⟨j,nd⟩ := mem_filter.mp hz
    obtain ⟨u,hu,t⟩ := neighbors_spec _ j
    obtain ⟨l,h',_⟩ := sites _ hu
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),nd⟩
  · intro z hz
    obtain ⟨u,hu,t⟩ := neighbors_spec _ (mem_filter.mp hz).1
    rcases t with rfl|rfl
    · exact (good u hu).1
    exact (good u hu).2
  intro a lo hi F dj size
  refine ⟨?_,necessary_rows⟩
  intro f
  have sub : F ⊆ Icc a M := f.1.trans (filter_subset _ _)
  obtain ⟨ap,am,lm,um⟩ := massroom a lo hi F sub size
  have missed : Icc (M/2) M \ (Icc a M \ F) ⊆ F := by
    intro n hn
    obtain ⟨k,no⟩ := mem_sdiff.mp hn
    obtain ⟨l,r⟩ := mem_Icc.mp k
    by_contra bad
    exact no (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨am.trans l,r⟩,bad⟩)
  exact sufficient_of_completed ap (by omega) f
    (complete _ (pins_safe sites am f.1 dj) ((high_rows_iff M _).mp f.2.2.2.2)
      ((Nat.cast_le.mpr (card_le_card missed)).trans size) lm um)

end
end Erdos287.Scheme16Extension
