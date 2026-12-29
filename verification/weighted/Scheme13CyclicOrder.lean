import verification.Scheme13WindowDual

/-! Discrete circular distance, and the initial-segment description
of each interval cut out by the visiting sets in the window bound. -/
namespace Erdos287.Scheme13CyclicOrder
open Finset Real Scheme13WindowDual
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def cw (L a b : ℕ) := if a ≤ b then b-a else L+b-a

variable {a b c L s : ℕ}

theorem self (L a : ℕ) : cw L a a = 0 := by simp [cw]

theorem zero (ha : a < L) (h : cw L a b = 0) : a = b := by
  unfold cw at h
  split at h <;> omega

theorem next (ha : a < L) (hb : b < L) (hc : c < L)
    (h : cw L a b ≤ cw L a c) :
    cw L a c = cw L a b + cw L b c := by
  unfold cw at *
  split_ifs at * <;> omega

theorem back (ha : a < L) (hb : b < L)
    (h : cw L b c ≤ cw L a c) :
    cw L a c = cw L a b + cw L b c := by
  unfold cw at *
  split_ifs at * <;> omega

theorem translate {j : ℕ} (lo : a < L) (hi : j < L) (e : b < L) :
    (a+b)%L = j ↔ cw L a j = b := by
  have z : 0 < L := by omega
  rcases lt_or_ge (a+b) L with t|t
  · rw [Nat.mod_eq_of_lt t,cw]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod t,Nat.mod_eq_of_lt (show a+b-L < L by omega),cw]
    split <;> omega

variable {ι : Type} [Fintype ι] {E : ℝ} {x : ι → ℝ} {j : ℕ}

def loc (s : ℕ) (E : ℝ) (x : ι → ℝ) (i : ι) := offset s x i % period s E

theorem panel_eq (hj : j < period s E) (i : ι) :
    i ∈ panel s E x j ↔ cw (period s E) (loc s E x i) j < s := by
  have hp : 0 < period s E := by omega
  have sl : s ≤ period s E := Nat.le_add_right _ _
  have lp : loc s E x i < period s E := Nat.mod_lt _ hp
  simp only [panel,mem_filter,mem_univ,true_and,visits,mem_image,mem_range]
  constructor
  · rintro ⟨u,h,r⟩
    have f : (loc s E x i+u)%period s E = j := by
      simpa only [loc,Nat.mod_add_mod] using r
    rw [(translate lp hj (h.trans_le sl)).mp f]
    exact h
  · intro h
    refine ⟨_,h,?_⟩
    have r := (translate lp hj (h.trans_le sl)).mpr rfl
    simpa only [loc,Nat.mod_add_mod] using r

theorem covers (hs : 0 < s) (E : ℝ) (x : ι → ℝ) (i : ι) :
    ∃ j ∈ range (period s E), i ∈ panel s E x j := by
  have hp : 0 < period s E := lt_of_lt_of_le hs (Nat.le_add_right _ _)
  have lp : loc s E x i < period s E := Nat.mod_lt _ hp
  exact ⟨_,mem_range.mpr lp,(panel_eq (x:=x) lp i).mpr (by rw [self]; exact hs)⟩

def Arc (L : ℕ) (f : ι → ℕ) (S A : Finset ι) (i : ι) :=
  i ∈ A ∧ ∃ t : ℕ, A = S.filter (fun k => cw L (f i) (f k) ≤ t)

theorem cut {S : Finset ι} (hj : j < period s E)
    (ne : (panel s E x j ∩ S).Nonempty) :
    ∃ i, Arc (period s E) (loc s E x) S (panel s E x j ∩ S) i := by
  let L := period s E
  let f := loc s E x
  have hp : 0 < L := Nat.zero_lt_of_lt hj
  have h (i : ι) : f i < L := Nat.mod_lt _ hp
  obtain ⟨i,e,u⟩ := exists_max_image (panel s E x j ∩ S) (fun a => cw L (f a) j) ne
  have k : cw L (f i) j < s := (panel_eq hj i).mp (mem_inter.mp e).1
  refine ⟨i,e,cw L (f i) j,?_⟩
  ext a
  rw [mem_filter,mem_inter,panel_eq hj]
  constructor
  · intro m
    have v := u a (mem_inter.mpr ⟨(panel_eq hj a).mpr m.1,m.2⟩)
    exact ⟨m.2,Nat.le.intro (back (h i) (h a) v).symm⟩
  · rintro ⟨m,t⟩
    have q := next (h i) (h a) hj t
    exact ⟨lt_of_le_of_lt (Nat.le.intro (Nat.add_comm _ _ |>.trans q.symm)) k,m⟩

end
end Erdos287.Scheme13CyclicOrder
