import Erdos287.Scheme16GreedyBasic

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {M N d : ℕ} {A P R D : Finset ℕ} {c : ℝ}

def dense (M : ℕ) := ((Icc (M/2+1) M).filter (fun z =>
  Even z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M)))

def banned (M : ℕ) (A R : Finset ℕ) :=
  let H := Icc (M/2) M \ A
  R ∪ {M} ∪ H ∪ H.image (·+1) ∪ H.image (·-1)

theorem banned_card (r : (R.card:ℝ) ≤ c*M) (h : ((Icc (M/2) M \ A).card:ℝ) ≤ c*M)
    (mc : 1 ≤ c*M) : ((banned M A R).card:ℝ) ≤ 5*c*M := by
  let H := Icc (M/2) M \ A
  have size : (banned M A R).card ≤ R.card + 1 + H.card + H.card + H.card := by
    unfold banned
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl)
    exact (card_union_le _ _).trans (by simp)
  have u := Nat.cast_le (α:=ℝ) |>.mpr size
  push_cast at u
  change (H.card:ℝ) ≤ c*M at h
  linarith only [u,r,h,mc]

theorem allowed_safe {n : ℕ} (lo : M < 2*n) (hi : n≤M) (e : Even n)
    (allowed : n ∉ banned M A R) : Safe M A n ∧ n ∉ R := by
  let H := Icc (M/2) M \ A
  unfold banned at allowed
  change n ∉ R ∪ {M} ∪ H ∪ H.image (·+1) ∪ H.image (·-1) at allowed
  simp only [mem_union,mem_singleton,not_or] at allowed
  obtain ⟨⟨⟨⟨r,ends⟩,h⟩,l⟩,u⟩ := allowed
  refine ⟨⟨?_,?_,?_,e,lo,by omega⟩,r⟩
  · exact of_not_not fun bad => h (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),bad⟩)
  · exact of_not_not fun bad => l (mem_image.mpr
      ⟨n-1,mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),bad⟩,by omega⟩)
  · exact of_not_not fun bad => u (mem_image.mpr
      ⟨n+1,mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),bad⟩,by omega⟩)

/-- Trim the second list before setting aside any greedy sites so that
it costs at most a fixed small fraction of the first list. -/
theorem disjoint_pools (mp : 0<M) (mc : 1 ≤ c*M) (le : c ≤ 1/100000)
    (r : (R.card:ℝ) ≤ c*M) (h : ((Icc (M/2) M \ A).card:ℝ) ≤ c*M)
    (lower : 105/1000 ≤ (mass (dense M):ℝ))
    (supply : ∃ S ⊆ Ioo (M/2) M, 8*c*M ≤ (S.card:ℝ) ∧
      ∀ n ∈ S, Even n ∧ n ∣ Nat.lcmUpto (cut N)) :
    ∃ P Q : Finset ℕ,
      (∀ n∈P, Safe M A n ∧ n∉R ∧ n ∣ Nat.lcmUpto (Nat.sqrt M)) ∧
      (∀ n∈Q, Safe M A n ∧ n∉R ∧ n∉P ∧ n ∣ Nat.lcmUpto (cut N)) ∧
      103/1000 ≤ (mass P:ℝ) ∧ c ≤ (mass Q:ℝ) := by
  let B := banned M A R
  have bu : (B.card:ℝ) ≤ 5*c*M := banned_card r h mc
  have m := Nat.cast_pos (α:=ℝ) |>.mpr mp
  obtain ⟨S,s,size,good⟩ := supply
  have f : (↑⌊8*c*(M:ℝ)⌋₊:ℝ) ≤ 8*c*M := Nat.floor_le (by linarith only [mc])
  obtain ⟨T,t,count⟩ := exists_subset_card_eq (Nat.cast_le.mp (f.trans size))
  let P := dense M \ (B ∪ T)
  let Q := T \ B
  have u (n : ℕ) (hn : n ∈ T) : M < 2*n ∧ n < M := by
    obtain ⟨l,g⟩ := mem_Ioo.mp (s (t hn))
    omega
  refine ⟨P,Q,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨i,w⟩ := mem_sdiff.mp hn
    obtain ⟨j,e,dv⟩ := mem_filter.mp i
    obtain ⟨l,g⟩ := mem_Icc.mp j
    obtain ⟨k,o⟩ := allowed_safe (by omega) g e (R:=R) (A:=A) (fun b => w (mem_union_left _ b))
    exact ⟨k,o,dv⟩
  · intro n hn
    obtain ⟨i,w⟩ := mem_sdiff.mp hn
    obtain ⟨l,g⟩ := u n i
    obtain ⟨e,dv⟩ := good n (t i)
    obtain ⟨k,o⟩ := allowed_safe l g.le e w
    exact ⟨k,o,fun v => (mem_sdiff.mp v).2 (mem_union_right _ i),dv⟩
  · let L := dense M \ P
    have sub : L ⊆ B ∪ T := by
      intro n hn
      obtain ⟨i,w⟩ := mem_sdiff.mp hn
      exact of_not_not fun b => w (mem_sdiff.mpr ⟨i,b⟩)
    have lc : L.card ≤ B.card+T.card := (card_le_card sub).trans (card_union_le _ _)
    rw [count] at lc
    have lc' := Nat.cast_le (α:=ℝ) |>.mpr lc
    rw [Nat.cast_add] at lc'
    have loss : (mass L:ℝ) ≤ 26*c := by
      refine (mass_upper mp ?_).trans ((div_le_iff₀ m).mpr ?_)
      · intro n hn
        have lo := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).1
        omega
      linarith only [lc',bu,f]
    have eq : (mass L:ℝ) = (mass (dense M):ℝ) - (mass P:ℝ) := sub_mass sdiff_subset
    linarith only [loss,le,lower,eq]
  · have q : (T.card:ℝ) ≤ (Q.card:ℝ)+(B.card:ℝ) := by
      have hq : T ⊆ Q ∪ B := by
        intro n hn
        by_cases w : n ∈ B
        · exact mem_union_right _ w
        exact mem_union_left _ (mem_sdiff.mpr ⟨hn,w⟩)
      exact_mod_cast (card_le_card hq).trans (card_union_le _ _)
    rw [count] at q
    refine le_trans ((le_div_iff₀ m).mpr ?_) (mass_lower ?_)
    · linarith only [q,mc,bu,Nat.lt_floor_add_one (8*c*(M:ℝ))]
    intro n hn
    have := u n (mem_sdiff.mp hn).1
    omega

end
end Erdos287.Scheme16Greedy
