import verification.Scheme13BandTransfer

/-! Locate a denominator by the portion of the reciprocal sum it
contributes. Closed mass intervals include either adjacent term when
the cut is a partial sum. -/
namespace Erdos287.Scheme13MassBands
open Filter Real Finset Scheme13IntervalIsolation Scheme13BandTransfer
open private log_strict from Erdos287.Scheme9GRHIsolatedScales
noncomputable section
set_option maxHeartbeats 1350000

def before (A : Finset ℕ) (n : ℕ) := ∑ j ∈ A with j < n, (1:ℝ)/j
def through (A : Finset ℕ) (n : ℕ) := ∑ j ∈ A with j ≤ n, (1:ℝ)/j

def Hit (p q : ℝ) (n : ℕ) :=
  ∃ A : Finset ℕ, IsExceptionalSet A ∧ n ∈ A ∧ before A n ≤ q ∧ p ≤ through A n

def Denominator (n : ℕ) := ∃ A : Finset ℕ, IsExceptionalSet A ∧ n ∈ A

variable {A S : Finset ℕ} {p q : ℝ} {a n M : ℕ}

theorem total (h : IsExceptionalSet A) : (∑ j ∈ A, (1:ℝ)/j) = 1 := by
  have v := congrArg (fun x : ℚ => (x:ℝ)) h.sum_inv_eq_one
  push_cast at v
  exact v

theorem full : Hit 0 1 = Denominator := by
  ext n
  constructor
  · rintro ⟨A,h,u,_⟩; exact ⟨A,h,u⟩
  rintro ⟨A,h,t⟩
  refine ⟨A,h,t,?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      (f := fun j : ℕ => (1:ℝ)/j)).trans (total h).le
  · unfold through; exact sum_nonneg (by intros; positivity)

theorem harmonic (ha : 2 ≤ a) (ham : a ≤ M)
    (s : S ⊆ Icc a M) (l : p ≤ ∑ j ∈ S, (1:ℝ)/j) :
    exp p*((a:ℝ)-1) ≤ M := by
  have low : p ≤ ∑ j ∈ Icc a M, (1:ℝ)/j :=
    l.trans (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity))
  have g : 0 < (a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < a by omega))
  have m : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [← add_sum_Ioc_eq_sum_Icc ham] at low
  exact ((lt_div_iff₀ g).mp ((lt_log_iff_exp_lt (by positivity)).mp
    (low.trans_lt (log_strict ha ham)))).le

theorem front (h : IsExceptionalSet A) (hn : n ∈ A) (l : p ≤ through A n) :
    exp 1*((A.min' h.nonempty:ℝ)-1) ≤ exp (1-p)*n := by
  have low := harmonic (h.two_le _ (A.min'_mem _)) (A.min'_le n hn)
    (fun j hj => mem_Icc.mpr ⟨A.min'_le _ (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    (show p ≤ ∑ j ∈ A with j ≤ n, (1:ℝ)/j from l)
  have t := mul_le_mul_of_nonneg_left low (exp_pos (1-p)).le
  rwa [← mul_assoc,← exp_add,sub_add_cancel] at t

theorem back (h : IsExceptionalSet A) (hn : n ∈ A) (l : before A n ≤ q) :
    exp (1-q)*((n:ℝ)-1) ≤ A.max' h.nonempty := by
  have r : 1-q ≤ ∑ j ∈ A with ¬ j < n, (1:ℝ)/j := by
    have eq := total h
    rw [← sum_filter_add_sum_filter_not A (fun j => j < n)] at eq
    unfold before at l
    linarith only [eq,l]
  exact harmonic (h.two_le _ hn) (A.le_max' n hn) (fun j hj => mem_Icc.mpr
    ⟨le_of_not_gt (mem_filter.mp hj).2,A.le_max' _ (mem_filter.mp hj).1⟩) r

theorem band (pq : p ≤ q) : Band (Hit p q) (exp (1-q)) (exp (1-p)) := by
  rintro n ⟨A,h,hn,b,t⟩
  let a := (A.min' h.nonempty:ℝ)
  have L := Scheme13Near.harmonic_upper h
  have e := (lt_div_iff₀ (exp_pos 1)).mp L
  have bound : exp (1-q)*((n:ℝ)-1) ≤ exp (1-p)*n :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (exp_pos (1-q)).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
  refine ⟨_,A.le_max' n hn,max (exp 1*(a-1)) (exp (1-q)*((n:ℝ)-1)),
    ⟨A,h,rfl,le_max_left _ _,max_le ?_ (back h hn b)⟩,le_max_right _ _,
      max_le (front h hn t) bound⟩
  rw [mul_comm]; exact e.le

theorem crossing (h : IsExceptionalSet A) (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ n ∈ A, before A n ≤ p ∧ p ≤ through A n := by
  classical
  let S := A.filter (fun n => p ≤ through A n)
  have high : through A (A.max' h.nonempty) = 1 := by
    unfold through
    rw [filter_eq_self.mpr (fun x hx => A.le_max' x hx),total h]
  have ne : S.Nonempty :=
    ⟨A.max' h.nonempty,mem_filter.mpr ⟨A.max'_mem _,hu.trans high.ge⟩⟩
  let t := S.min' ne
  have ht : t ∈ S := S.min'_mem ne
  obtain ⟨ta,tu⟩ := mem_filter.mp ht
  refine ⟨t,ta,?_,tu⟩
  let U := A.filter (fun j => j < t)
  by_cases c : U.Nonempty
  · let m := U.max' c
    have hm : m ∈ U := U.max'_mem c
    have lt := (mem_filter.mp hm).2
    by_contra! z
    have l : before A t ≤ through A m :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr
        ⟨(mem_filter.mp hj).1, U.le_max' _ hj⟩) (fun _ _ _ => by positivity)
    exact lt.not_ge (S.min'_le m (mem_filter.mpr ⟨(mem_filter.mp hm).1,z.le.trans l⟩))
  · change (∑ j ∈ U, (1:ℝ)/j) ≤ p
    rw [not_nonempty_iff_eq_empty.mp c,sum_empty]
    exact hp


end
end Erdos287.Scheme13MassBands
