import Erdos287.Scheme12Calibration
import Erdos287.Scheme12Conditioning

namespace Erdos287.Scheme12SignedModel
open Finset Filter Chen.LinearSieve Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Pair (Marks)
open Scheme12Mixture Scheme12Conditioning Scheme12Calibration
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
variable {roots : Roots ι T P}

def unblocked (M : Marks roots) (x : Sample T P) : Finset ℕ :=
  (univ.filter fun p : PrimeIndex T P => x p ∈ free M p).image Subtype.val

omit [DecidableEq ι] in
theorem product_eq (M : Marks roots) (x : Sample T P) :
    sieveProduct (unblocked M x) primeDensity (T+1) = ∏ p, (1-g M p (x p)) := by
  let f := fun n : ℕ => 1 - if n ∈ unblocked M x then primeDensity n else 0
  have sub : goodPrimes P T ⊆ range (T+1) := fun p h =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp h).1).2)
  have eq : ∏ p ∈ goodPrimes P T, f p = ∏ p ∈ range (T+1), f p := by
    apply prod_subset sub
    intro p _ hp
    have nu : p ∉ unblocked M x := by
      intro h
      obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact hp q.property
    simp [f,nu]
  change ∏ p ∈ range (T+1), f p = _
  rw [← eq,← prod_coe_sort]
  refine prod_congr rfl fun p _ => ?_
  have hit : p.val ∈ unblocked M x ↔ x p ∈ free M p := by
    simp [unblocked]
  have pr := (mem_filter.mp p.property).2.1
  simp [f,g,hit,Nat.totient_prime pr,Nat.cast_sub pr.one_le,one_div]

theorem signed_model_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ {P : ℕ} {r : Roots ι (cutoff D) P} (M : Marks r),
      (∀ p : PrimeIndex (cutoff D) P, 4 ≤ p.val) → ∀ y : (ι → ℕ) → ℝ,
      modelMean (oneSet M) (fun x => Z r y x ^ 2 *
        rosserEval (unblocked M x) primeDensity (cutoff D + 1) true D) ≤
       (2 * Real.exp Real.eulerMascheroniConstant / 3 + ε) *
         (V M * mixMean M (α M) (fun x => Z r y x ^ 2)) := by
  filter_upwards [averaged_calibration he] with D hd
  intro P r M hp y
  have h := hd (Fintype.piFinset (oneSet M)) (unblocked M) (fun _ => 1)
    (Z r y) (fun _ _ => zero_le_one) (by
      intro x _ p hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact ⟨(mem_filter.mp q.property).2.1, by have := hp q; omega⟩)
  simp only [one_mul,product_eq] at h
  rw [← square_change_of_law M hp y,modelMean,modelMean,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  simpa only [mul_comm] using h

end
end Erdos287.Scheme12SignedModel
