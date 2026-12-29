import Erdos287.Scheme16Start
import Erdos287.Scheme16Resources
import Erdos287.Scheme16HighClear

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme16Census Scheme15Band
noncomputable section
set_option maxHeartbeats 1600000

variable {M a : ℕ}

def Census (M : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ M →
    |((B M a).card:ℝ) - ((M:ℝ)-a)*log (2*F₀ M)/log M| ≤ 100*M/log M

theorem bad_card (c : Census M) (ap : 1 ≤ a) (am : a ≤ M) :
    |((B M a).card:ℝ) - ((M:ℝ)-a)*rate M| ≤ 100*(unit M*M) := by
  have h := c a ap am
  unfold rate unit
  convert h using 1 <;> ring_nf

theorem Scale.prefix (s : Scale M) (c : Census M) (ap : 1 ≤ a)
    (am : a ≤ M) (n : ℕ) (hn : n ∈ Icc a M) :
    |(pref (B M a) n:ℝ) - rate M * (pref (Icc a M) n:ℝ)| ≤ 201*(unit M*M) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have id : (B M a).filter (· ≤ n) = B M a \ B M (n+1) := by
    ext j
    constructor
    · intro h
      obtain ⟨ha,le⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨ha,fun bad => by
        have t := (mem_Icc.mp (mem_filter.mp bad).1).1
        omega⟩
    · intro h
      obtain ⟨ha,ne⟩ := mem_sdiff.mp h
      refine mem_filter.mpr ⟨ha,?_⟩
      by_contra! bad
      exact ne (mem_filter.mpr ⟨mem_Icc.mpr ⟨bad,(mem_Icc.mp (mem_filter.mp ha).1).2⟩,
        (mem_filter.mp ha).2⟩)
  have sub : B M (n+1) ⊆ B M a := by
    intro j hj
    obtain ⟨h,d⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp h).1;omega,(mem_Icc.mp h).2⟩,d⟩
  have w : |((B M (n+1)).card:ℝ)-((M:ℝ)-((n:ℝ)+1))*rate M| ≤ 101*(unit M*M) := by
    rcases hi.eq_or_lt with e|u
    · rw [e,show B M (M+1) = ∅ by simp [B],card_empty,Nat.cast_zero]
      ring_nf
      rw [abs_of_nonneg s.r]
      linarith only [s.big,s.k,s.bs.2.2.1,s.up,show shift M = rate M + 1000*unit M from rfl]
    have v := bad_card c (by omega : 1 ≤ n+1) u
    push_cast at v
    exact v.trans (by linarith [s.big])
  have v := bad_card c ap am
  rw [pref_all lo hi,pref,id,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2,
    (abs_le.mp w).1,(abs_le.mp w).2])

theorem Scale.bad_mass (s : Scale M) (c : Census M) :
    rate M - 804*unit M ≤ (mass (B M (start M)):ℝ) ∧
    (mass (B M (start M)):ℝ) ≤ rate M + 813*unit M := by
  obtain ⟨m,hi⟩ := s.nat
  have ap : 0 < start M := by omega
  have u := s.prefix c ap hi
  have sub : B M (start M) ⊆ Icc (start M) M := filter_subset _ _
  have loss : 201*(unit M*M)/(start M:ℝ) ≤ 804*unit M := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left s.lower s.up.le]
  have p := s.up
  have r := s.r
  have v := s.interval
  have d : rate M ≤ shift M := by unfold shift;linarith
  have ds : shift M ≤ 1 := by linarith [s.k,s.bs.2.2.1]
  constructor
  · refine le_trans ?_ (weighted_lower (b:=201*(unit M*M)) (r:=rate M)
      ap hi sub (Subset.refl _) (fun n hn => by linarith only [(abs_le.mp (u n hn)).1]))
    linarith only [loss,mul_le_mul_of_nonneg_left
      (show 1 ≤ (mass (Icc (start M) M):ℝ) by linarith) r]
  · refine (weighted_upper (b:=201*(unit M*M)) (r:=rate M)
      ap hi sub (Subset.refl _) (fun n hn => by linarith only [(abs_le.mp (u n hn)).2])).trans ?_
    linarith only [loss,mul_le_mul_of_nonneg_left v.2 r,s.sm,
      mul_le_mul_of_nonneg_right d (r.trans d),mul_le_mul_of_nonneg_right (d.trans ds) p.le]

end
end Erdos287.Scheme16
