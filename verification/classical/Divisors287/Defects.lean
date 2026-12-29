import Divisors287.SieveCount

/-! Quantitative alternatives for an arbitrary finite set. A defect is a
pair of consecutive missing integers in the prescribed upper interval. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 1100000

variable {S : Finset ℕ} {D M : ℕ}

/-- Counting only the uncovered members of a chosen family is enough. -/
theorem charged {b : ℕ} {Z : Finset ℕ} (H : family D M b Z)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) :
    Z.card ≤ (Z ∩ missed M S).card + 2*(large D M S).card := by
  classical
  let T := Z \ missed M S
  let P := large D M S
  have hp : T ⊆ P.image (fun p => b*p) ∪ P.image (fun p => (b+1)*p-1) := by
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    obtain ⟨lo,hi,p,q,hp,hq,e,f,r,s,j,k⟩ := H.2.2 z u
    by_cases w : z ∈ S
    · exact mem_union_left _ (mem_image.mpr
        ⟨p,in_large hS hp r j w (by rw [e]; exact dvd_mul_left _ _),e.symm⟩)
    have a : z+1 ∈ S := by
      by_contra he
      exact v (mem_filter.mpr ⟨mem_range.mpr hi,lo,w,he⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨q,in_large hS hq s k a (by rw [f]; exact dvd_mul_left _ _),by rw [← f]; omega⟩)
  have h : T.card ≤ 2 * P.card := by
    rw [two_mul]
    exact (card_le_card hp).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [← card_inter_add_card_sdiff Z (missed M S)]
  exact Nat.add_le_add_left h _

theorem radical (D M : ℕ) (S : Finset ℕ) :
    (∏ p ∈ large D M S, p) ∣ (mass S).den :=
  (prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd _)

theorem log_den (h : D^2 ≤ M) (hm : 0 < M) (hd : 0 < D) :
    ((large D M S).card:ℝ) * Real.log M ≤ 2 * Real.log (mass S).den := by
  have aux : M^(large D M S).card ≤ (mass S).den^2 := by
    calc
      _ = ∏ _ ∈ large D M S, M := (prod_const _).symm
      _ ≤ ∏ p ∈ large D M S, p^2 := by
        refine prod_le_prod fun p hp => ?_
        have u := (mem_filter.mp hp).2
        have e : D ≤ p := by
          by_contra! v
          have g := Nat.mul_lt_mul_of_pos_left v hd
          rw [sq] at h
          omega
        exact u.le.trans (by rw [sq]; exact Nat.mul_le_mul_right p e)
      _ = (∏ p ∈ large D M S, p)^2 := prod_pow _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd (mass S).den_pos (radical D M S)) _
  have log := Real.log_le_log (by positivity : (0:ℝ) < (M:ℝ)^(large D M S).card)
    (by exact_mod_cast aux : (M:ℝ)^(large D M S).card ≤ ((mass S).den:ℝ)^2)
  simpa only [Real.log_pow, Nat.cast_ofNat] using log

/-- The logarithm of the reciprocal of the open left endpoint ratio. -/
def cutoff : ℝ := Real.log (1060001/389970)

theorem cutoff_lt : cutoff < 1 := by
  rw [cutoff,Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 1060001/389970)]
  linarith [Real.exp_one_gt_d9]

def dense (S : Finset ℕ) (M : ℕ) : Prop :=
  M ∈ S ∧ (∀ n ∈ S, 0 < n ∧ n ≤ M) ∧
  cutoff ≤ (mass S:ℝ) ∧ ∀ i ∈ S, ∀ z, i ≤ z → z < M → z ∈ S ∨ z+1 ∈ S

theorem no_defects (hm : 100000 ≤ M) (hs : dense S M) : missed M S = ∅ := by
  obtain ⟨hM,H,hcut,hcover⟩ := hs
  have hn : S.Nonempty := ⟨M,hM⟩
  let m := S.min' hn
  have low : (m:ℝ) - 1 ≤ (389970 / 1060001:ℝ)*M := by
    have hM' : (100000:ℝ) ≤ M := by exact_mod_cast hm
    by_cases h : 1 < m
    · have u : S ⊆ Icc m M := fun n a => mem_Icc.mpr ⟨min'_le _ _ a,(H n a).2⟩
      have w : cutoff ≤ ∑ n ∈ S, (n:ℝ)⁻¹ := by simpa [mass] using hcut
      have v := w.trans ((sum_le_sum_of_subset_of_nonneg u (by intros; positivity)).trans
        (sum_reciprocals_Icc_le_log_div h (min'_le _ _ hM)))
      have hm' : (1:ℝ) < m := by exact_mod_cast h
      have pos : 0 < (M:ℝ) / ((m:ℝ)-1) := div_pos (by linarith) (by linarith)
      rw [cutoff, Real.log_le_log_iff (by norm_num) pos,le_div_iff₀ (by linarith)] at v
      linarith
    · have v : (m:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt h
      linarith
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨a,b,c,d⟩ := mem_filter.mp hz
  have hr : (m:ℝ) < (z:ℝ)+1 := by linarith [low.trans_lt b]
  have r : m ≤ z := Nat.le_of_lt_succ (by exact_mod_cast hr : m < z+1)
  exact (hcover m (min'_mem _ hn) z r (mem_range.mp a)).elim c d

end
end Erdos287.Denominator
