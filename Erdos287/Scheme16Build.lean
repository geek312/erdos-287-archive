import Erdos287.Scheme16Omissions
import Erdos287.Scheme16Census
import Erdos287.Scheme13PairObstruction

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme16Census Scheme13UnitSets Scheme13PairObstruction
noncomputable section
set_option maxHeartbeats 1600000

variable {M : ℕ} {A : Finset ℕ}

def pairs (M : ℕ) :=
  (Ico (start M) M).filter (fun n => n ∈ B M (start M) ∧ n+1 ∈ B M (start M))

structure Built (M : ℕ) (A : Finset ℕ) : Prop where
  sub : A ⊆ smooth M
  last : M ∈ A
  total : mass A = 1
  cost : ((smooth M \ A).card:ℝ) ≤ 1820*unit M*M

theorem construct :
    ∀ᶠ M : ℕ in atTop, good M → ∃ A, Built M A := by
  filter_upwards [scales,census,Scheme16High.high_clear,variable_completion]
    with M s c h v ok
  obtain ⟨a,b⟩ := s.nat
  obtain ⟨D,sub,prop,sz,den⟩ := h (start M) (by omega)
    (by have := s.point.2.1;omega)
  have hd : Costs M D := ⟨sub,prop,sz⟩
  obtain ⟨l,r⟩ := s.price c hd
  have u := v _ _ (s.allowed c hd) (show 2*start M+2≤M by have := s.point.2.1;omega)
  rw [init_eq] at u
  have k := s.k
  unfold shift at k
  obtain ⟨A,sa,total,_,last,_⟩ := u l (r.trans (by linarith only [k,s.r,s.up])) den
  have ma : M ∈ A := last.mpr (mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨b,le_rfl⟩,ok⟩,fun g => (lt_irrefl M) (prop _ g).2.2.1⟩)
  have su : A ⊆ smooth M := sa.trans sdiff_subset
  refine ⟨A,su,ma,total,?_⟩
  have mp := zero_lt_one.trans s.win.mp
  have t : (mass (smooth M \ A):ℝ) ≤ 1820*unit M := by
    have w : mass (smooth M \ A) = mass (Icc (start M) M) - mass (B M (start M)) - 1 := by
      have f : smooth M = Icc (start M) M \ B M (start M) := by simpa using (init_eq M ∅).symm
      have l' : B M (start M) ⊆ Icc (start M) M := filter_subset _ _
      rw [show mass (smooth M \ A) = mass (smooth M) - mass A from sum_sdiff_eq_sub su,
        f,total,show mass (Icc (start M) M \ B M (start M)) = _ from sum_sdiff_eq_sub l']
      rfl
    rw [w];push_cast
    have up := s.interval.2
    unfold shift at up
    linarith only [up,(s.bad_mass c).1,s.up]
  rw [cast_mass] at t
  have v' : ∑ _ ∈ smooth M \ A, (1:ℝ)/M ≤ 1820*unit M := by
    refine le_trans (sum_le_sum ?_) t
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hi)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ mp] at v'
  exact v'

theorem Built.rep (q : Built M A) (s : Scale M) : Representation A := by
  refine ⟨⟨M,q.last⟩,fun n hn => s.nat.1.trans (mem_Icc.mp (mem_filter.mp (q.sub hn)).1).1,?_⟩
  simpa only [mass,one_div] using q.total

theorem Built.maximum (q : Built M A) (h : A.Nonempty) : A.max' h = M :=
  le_antisymm (mem_Icc.mp (mem_filter.mp (q.sub (A.max'_mem h))).1).2 (A.le_max' _ q.last)

theorem Built.gaps (q : Built M A) (h : A.Nonempty) :
    ((missing A h).card:ℝ) ≤ (pairs M).card + 3640*(M:ℝ)/log M := by
  let L := smooth M \ A
  have incl : missing A h ⊆ pairs M ∪ (L ∪ L.image (fun n => n-1)) := by
    intro j hj
    obtain ⟨r,x,y⟩ := mem_filter.mp hj
    obtain ⟨l,u⟩ := mem_Ico.mp r
    rw [q.maximum h] at u
    have lo := (mem_Icc.mp (mem_filter.mp (q.sub (A.min'_mem h))).1).1.trans l
    by_cases k : j ∈ smooth M
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨k,x⟩))
    by_cases t : j+1 ∈ smooth M
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨j+1,mem_sdiff.mpr ⟨t,y⟩,by simp⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,u⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,u.le⟩,fun d => k (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,u.le⟩,d⟩)⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,fun d => t (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,d⟩)⟩⟩)
  have n := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  have r : ((missing A h).card:ℝ) ≤ (pairs M).card + ((L.card:ℝ)+L.card) := by exact_mod_cast n
  refine r.trans ?_
  have z : (L.card:ℝ) ≤ 1820*unit M*M := q.cost
  unfold unit at z
  rw [div_eq_mul_one_div (3640*M:ℝ)]
  linarith

end
end Erdos287.Scheme16
