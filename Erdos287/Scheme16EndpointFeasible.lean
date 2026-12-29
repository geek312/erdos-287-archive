import Erdos287.Scheme16EndpointRows

/-! The necessary row test obtained from a representation by restoring all its omitted low sites. -/
namespace Erdos287.Scheme16Extension
open Filter Finset Real Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1200000

def high (M a : ℕ) := (Icc a M).filter (fun z => ¬ z ∣ Nat.lcmUpto (Nat.sqrt M))

def Feasible (M a : ℕ) (F : Finset ℕ) : Prop :=
  F ⊆ high M a ∧ a ∉ F ∧ M ∉ F ∧
    (∀ z ∈ F, z+1 ∉ F) ∧ HighRows M (Icc a M \ F)

def Endpoints (M a : ℕ) (A : Finset ℕ) : Prop :=
  ∃ h : IsExceptionalSet A, A.min' h.nonempty = a ∧ A.max' h.nonempty = M

def Realized (M a : ℕ) (F : Finset ℕ) : Prop :=
  ∃ A : Finset ℕ, Endpoints M a A ∧ high M a \ A = F

variable {M a : ℕ} {A F : Finset ℕ}

theorem high_rows_of_endpoints (h : IsExceptionalSet A)
    (l : A.min' h.nonempty = a) (r : A.max' h.nonempty = M) :
    Feasible M a (high M a \ A) := by
  have hi : A ⊆ Icc a M := fun n hn => mem_Icc.mpr
    ⟨l.symm.trans_le (min'_le _ _ hn),(le_max' _ _ hn).trans_eq r⟩
  have am : a ∈ A := l ▸ A.min'_mem h.nonempty
  have mm : M ∈ A := r ▸ A.max'_mem h.nonempty
  refine ⟨sdiff_subset,fun e => (mem_sdiff.mp e).2 am,fun e => (mem_sdiff.mp e).2 mm,?_,?_⟩
  · intro z hz hz'
    obtain ⟨m,na⟩ := mem_sdiff.mp hz
    have lo := (mem_Icc.mp (mem_filter.mp m).1).1
    obtain ⟨m',nb⟩ := mem_sdiff.mp hz'
    have ub := (mem_Icc.mp (mem_filter.mp m').1).2
    exact (h.gap_le_two z (l.trans_le lo) ((Nat.lt_of_succ_le ub).trans_eq r.symm)).elim na nb
  have s : mass A = 1 := by simpa only [mass,one_div] using h.sum_inv_eq_one
  intro p hp
  have eq : selection M p (Icc a M \ (high M a \ A)) = selection M p A := by
    ext n
    constructor
    · intro x
      obtain ⟨y,dv⟩ := mem_filter.mp x
      obtain ⟨bnd,no⟩ := mem_sdiff.mp y
      obtain ⟨lo,_⟩ := mem_Icc.mp bnd
      have al : 2≤a := h.two_le _ am
      have notlow := (high_sites (M:=M) (show 0<n by omega)).mpr ⟨p,hp,dv⟩
      refine mem_filter.mpr ⟨?_,dv⟩
      by_contra bad
      exact no (mem_sdiff.mpr ⟨mem_filter.mpr ⟨bnd,notlow⟩,bad⟩)
    · intro x
      obtain ⟨z,dv⟩ := mem_filter.mp x
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi z,fun bad => (mem_sdiff.mp bad).2 z⟩,dv⟩
  have e : rowSum M p (Icc a M \ (high M a \ A)) = rowSum M p A := by
    rw [rowSum,eq,rowSum]
  rw [e]
  exact ((high_rows_iff M A).mpr (by simp [s])) p hp

theorem necessary_rows (h : Realized M a F) : Feasible M a F := by
  obtain ⟨A,⟨e,l,r⟩,rfl⟩ := h
  exact high_rows_of_endpoints e l r

theorem sufficient_of_completed (ha : 2≤a) (am : a≤M) (f : Feasible M a F)
    (done : Completed M (Icc a M \ F)) : Realized M a F := by
  obtain ⟨s,l,r,n,_⟩ := f
  obtain ⟨A,sub,h,_,_,safe⟩ := done
  have lo : a ∈ Icc a M \ F := mem_sdiff.mpr ⟨left_mem_Icc.mpr am,l⟩
  have hi : M ∈ Icc a M \ F := mem_sdiff.mpr ⟨right_mem_Icc.mpr am,r⟩
  refine ⟨A,safe_completion ha lo hi sdiff_subset ?_ sub (fun t ht => (safe t ht).1) h,?_⟩
  · intro z u v
    by_cases j : z ∈ F
    · exact Or.inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,v⟩,n z j⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨u,v.le⟩,j⟩)
  ext z
  constructor
  · intro k
    obtain ⟨i,out⟩ := mem_sdiff.mp k
    obtain ⟨bnd,bad⟩ := mem_filter.mp i
    by_contra no
    exact bad (safe z (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨bnd,no⟩,out⟩)).2
  · intro j
    exact mem_sdiff.mpr ⟨s j,fun x => (mem_sdiff.mp (sub x)).2 j⟩

end
end Erdos287.Scheme16Extension
