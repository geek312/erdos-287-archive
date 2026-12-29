import Mathlib

/-! Variance from neighborhoods of local priority minima. Neither the test
set nor any neighborhood has to contain the other. -/
namespace Erdos287.Priority
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def size (N : ι → Finset ι) (u : ι) : ℝ := 1 + ((N u).card : ℝ)

def common (N : ι → Finset ι) (u v : ι) : ℝ :=
  ((N u ∩ N v).card : ℝ)

/-- Every common neighbor x is charged once for each v in S adjacent to x. -/
theorem common_sum_le (S : Finset ι) (N : ι → Finset ι) (D : ℝ)
    (symm : ∀ u v, v ∈ N u ↔ u ∈ N v)
    (degree : ∀ x, ((N x).card : ℝ) ≤ D) (u : ι) :
    ∑ v ∈ S, common N u v ≤ D * ((N u).card : ℝ) := by
  calc
    _ = ∑ v ∈ S, ∑ x ∈ N u, if x ∈ N v then (1:ℝ) else 0 := by
      simp [common]
    _ = ∑ x ∈ N u, ∑ v ∈ S, if v ∈ N x then (1:ℝ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun v _ => ?_))
      simp only [symm v x]
    _ ≤ ∑ _x ∈ N u, D := by
      refine sum_le_sum fun x _ => ?_
      rw [Finset.sum_boole,Finset.filter_mem_eq_inter]
      exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) (degree x)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem normalized_common_le (S : Finset ι) (N : ι → Finset ι) (D : ℝ)
    (symm : ∀ u v, v ∈ N u ↔ u ∈ N v)
    (degree : ∀ x, ((N x).card : ℝ) ≤ D) (u : ι) :
    ∑ v ∈ S, common N u v / size N u ≤ D := by
  have pos : 0 < size N u := by unfold size; positivity
  have nonneg : 0 ≤ D := (Nat.cast_nonneg _).trans (degree u)
  rw [← sum_div]
  apply (div_le_iff₀ pos).mpr
  exact (common_sum_le S N D symm degree u).trans
    (mul_le_mul_of_nonneg_left (by unfold size; linarith) nonneg)

/-- No symmetry of C, positivity of C or probabilistic construction is assumed.
Only the upper bounds on its three kinds of entries enter the estimate. -/
theorem variance_le (S : Finset ι) (N : ι → Finset ι) (D L : ℝ)
    (symm : ∀ u v, v ∈ N u ↔ u ∈ N v)
    (degree : ∀ x, ((N x).card : ℝ) ≤ D)
    (C : ι → ι → ℝ) (w : ι → ℝ) (weight : ∀ u ∈ S, 0 ≤ w u ∧ w u ≤ L)
    (diag : ∀ u ∈ S, C u u ≤ D)
    (edge : ∀ u ∈ S, ∀ v ∈ S, v ∈ N u → C u v ≤ 0)
    (other : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → v ∉ N u →
      C u v ≤ common N u v / (size N u + size N v - common N u v)) :
    (∑ u ∈ S, ∑ v ∈ S, w u * w v * C u v) ≤ 2*D*(S.card:ℝ)*L^2 := by
  have row (u : ι) (hu : u ∈ S) :
      (∑ v ∈ S, w u * w v * C u v) ≤ L^2 * (D+D) := by
    have hD := (Nat.cast_nonneg _).trans (degree u)
    have hL := (weight u hu).1.trans (weight u hu).2
    have pos : 0 < size N u := by unfold size; positivity
    calc
      _ ≤ ∑ v ∈ S, L^2 * ((if v = u then D else 0) + common N u v / size N u) := by
        refine sum_le_sum fun v hv => ?_
        have nn : 0 ≤ common N u v := Nat.cast_nonneg _
        have p : 0 ≤ common N u v / size N u := div_nonneg nn pos.le
        have b : C u v ≤ (if v = u then D else 0) + common N u v / size N u := by
          by_cases h : v = u
          · subst v
            rw [if_pos rfl]
            exact (diag u hu).trans (le_add_of_nonneg_right p)
          rw [if_neg h, zero_add]
          by_cases adj : v ∈ N u
          · exact (edge u hu v hv adj).trans p
          have small : common N u v ≤ ((N v).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card inter_subset_right)
          refine (other u hu v hv (Ne.symm h) adj).trans ?_
          apply div_le_div_of_nonneg_left nn pos
          have : common N u v ≤ size N v := by unfold size; linarith only [small]
          linarith only [this]
        have wd : w u * w v ≤ L^2 := by
          rw [sq]
          exact mul_le_mul (weight u hu).2 (weight v hv).2 (weight v hv).1 hL
        exact (mul_le_mul_of_nonneg_left b
          (mul_nonneg (weight u hu).1 (weight v hv).1)).trans
          (mul_le_mul_of_nonneg_right wd (add_nonneg (by split <;> simp [hD]) p))
      _ ≤ L^2 * (D+D) := by
        rw [← mul_sum,sum_add_distrib,sum_ite_eq',if_pos hu]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (normalized_common_le S N D symm degree u)) (sq_nonneg L)
  calc
    _ ≤ ∑ _u ∈ S, L^2 * (D+D) := sum_le_sum row
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

def LocalMinimum {α : Type*} [LinearOrder α] (N : ι → Finset ι)
    (priority : ι → α) (u : ι) : Prop :=
  ∀ v ∈ N u, priority u < priority v

omit [DecidableEq ι] in
/-- Strict minima are independent even if ties are possible elsewhere. -/
theorem local_minima_independent {α : Type*} [LinearOrder α]
    {N : ι → Finset ι} (symm : ∀ u v, v ∈ N u ↔ u ∈ N v)
    (priority : ι → α) {u v : ι}
    (hu : LocalMinimum N priority u) (hv : LocalMinimum N priority v) : v ∉ N u := by
  intro h
  exact (lt_asymm (hu v h) (hv u ((symm u v).mp h)))

end
end Erdos287.Priority
